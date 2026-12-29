-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SurfaceCycles.Defs
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.ODE.PicardLindelof
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas

/-!
# Section 4 ODE, Fréchet completeness, smoothness of return lifts, and rotation-number continuity

This module proves, completely from Lean's three standard axioms:
1. `CompleteSpace SmoothTorusFamily` and `BaireSpace SmoothTorusFamily`.
2. Global existence, uniqueness, `1`-equivariance, variational derivative formula, `C^∞`
   smoothness (`ContDiff ℝ ∞`), and `C^∞` invertibility of the 1D time-dependent periodic
   ODE flow `odeFlow f t x₀` solving `∂_t Φ = f(t, Φ), Φ(0, x₀) = x₀`.
3. Existence, uniqueness, `IsSmoothCircleDiffeoLift`, and joint `C¹`-continuity of
   `torusReturnLift V lam` for `V.HasPosT` and `lam ∈ [0, 1]`.
4. `C⁰`-continuity of `CircleDeg1Lift.translationNumber` and joint continuity of
   `liftedRotNum V lam` on `{V | V.HasPosT} × [0, 1]`.
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff Classical Pointwise

namespace SurfaceCycles

/-! ## 1. Completeness and Baire property of `SmoothTorusFamily` -/

lemma torusFamilyDom_convex : Convex ℝ torusFamilyDom :=
  (convex_Icc (0 : ℝ) 1).prod convex_univ

lemma SmoothTorusFamily.vec_sub_periodic_t (V W : SmoothTorusFamily) (lam t x : ℝ) :
    (V.vec (lam, t + 1, x) - W.vec (lam, t + 1, x)) = (V.vec (lam, t, x) - W.vec (lam, t, x)) := by
  rw [V.periodic_t, W.periodic_t]

lemma SmoothTorusFamily.vec_sub_periodic_x (V W : SmoothTorusFamily) (lam t x : ℝ) :
    (V.vec (lam, t, x + 1) - W.vec (lam, t, x + 1)) = (V.vec (lam, t, x) - W.vec (lam, t, x)) := by
  rw [V.periodic_x, W.periodic_x]

lemma iteratedFDerivWithin_torusFamilyDom_add_shift {k : ℕ}
    {f : ℝ × ℝ × ℝ → ℝ × ℝ} {c : ℝ × ℝ × ℝ} (hc1 : c.1 = 0)
    (hper : ∀ p, f (p + c) = f p) (p : ℝ × ℝ × ℝ) :
    iteratedFDerivWithin ℝ k f torusFamilyDom (p + c) =
      iteratedFDerivWithin ℝ k f torusFamilyDom p := by
  have hvadd : c +ᵥ torusFamilyDom = torusFamilyDom := by
    ext ⟨lam, t, x⟩
    simp only [Set.mem_vadd_set, torusFamilyDom, mem_prod, mem_univ, and_true]
    constructor
    · rintro ⟨⟨l, u, v⟩, hl, heq⟩
      have h1 : c.1 + l = lam := congrArg Prod.fst heq
      rw [hc1, zero_add] at h1
      rwa [← h1]
    · intro hlam
      refine ⟨(lam, t - c.2.1, x - c.2.2), hlam, ?_⟩
      ext <;> simp [hc1]
  have hcomp := iteratedFDerivWithin_comp_add_right (𝕜 := ℝ) (n := k) (f := f) (s := torusFamilyDom) c p
  rw [hvadd] at hcomp
  have hfeq : (fun q => f (q + c)) = f := funext hper
  rw [hfeq] at hcomp
  exact hcomp.symm

lemma SmoothTorusFamily.norm_iteratedFDerivWithin_le_ckNorm (k : ℕ) (V W : SmoothTorusFamily)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ torusFamilyDom) :
    ‖iteratedFDerivWithin ℝ k (fun q => V.vec q - W.vec q) torusFamilyDom p‖ ≤ ckNorm k V W := by
  rcases p with ⟨lam, t, x⟩
  have hlam : lam ∈ Icc (0 : ℝ) 1 := hp.1
  have hper_t : ∀ (n : ℤ) (a b : ℝ),
      iteratedFDerivWithin ℝ k (fun q => V.vec q - W.vec q) torusFamilyDom (lam, a + n, b) =
        iteratedFDerivWithin ℝ k (fun q => V.vec q - W.vec q) torusFamilyDom (lam, a, b) := by
    intro n a b
    induction n using Int.induction_on generalizing a with
    | zero => simp
    | succ n ih =>
      have h1 := iteratedFDerivWithin_torusFamilyDom_add_shift (k := k)
        (f := fun q => V.vec q - W.vec q) (c := (0, 1, 0)) rfl
        (fun ⟨l, u, v⟩ => by simpa [Prod.add_def] using SmoothTorusFamily.vec_sub_periodic_t V W l u v)
        (lam, a + (n : ℝ), b)
      have heq : (lam, a + (n : ℝ), b) + (0, 1, 0) = (lam, a + (((n : ℤ) + 1 : ℤ) : ℝ), b) := by
        ext <;> simp [add_assoc]
      rw [← heq, h1]
      exact ih a
    | pred n ih =>
      have h1 := iteratedFDerivWithin_torusFamilyDom_add_shift (k := k)
        (f := fun q => V.vec q - W.vec q) (c := (0, 1, 0)) rfl
        (fun ⟨l, u, v⟩ => by simpa [Prod.add_def] using SmoothTorusFamily.vec_sub_periodic_t V W l u v)
        (lam, a + (-(n : ℝ) - 1), b)
      have heq1 : (lam, a + (-(n : ℝ) - 1), b) + (0, 1, 0) = (lam, a + (↑(-(n : ℤ)) : ℝ), b) := by
        ext <;> simp; ring
      have heq2 : a + (↑(-(n : ℤ) - 1) : ℝ) = a + (-(n : ℝ) - 1) := by push_cast; ring
      rw [heq2, ← h1, heq1, ih]
  have hper_x : ∀ (n : ℤ) (a b : ℝ),
      iteratedFDerivWithin ℝ k (fun q => V.vec q - W.vec q) torusFamilyDom (lam, a, b + n) =
        iteratedFDerivWithin ℝ k (fun q => V.vec q - W.vec q) torusFamilyDom (lam, a, b) := by
    intro n a b
    induction n using Int.induction_on generalizing b with
    | zero => simp
    | succ n ih =>
      have h1 := iteratedFDerivWithin_torusFamilyDom_add_shift (k := k)
        (f := fun q => V.vec q - W.vec q) (c := (0, 0, 1)) rfl
        (fun ⟨l, u, v⟩ => by simpa [Prod.add_def] using SmoothTorusFamily.vec_sub_periodic_x V W l u v)
        (lam, a, b + (n : ℝ))
      have heq : (lam, a, b + (n : ℝ)) + (0, 0, 1) = (lam, a, b + (((n : ℤ) + 1 : ℤ) : ℝ)) := by
        ext <;> simp [add_assoc]
      rw [← heq, h1]
      exact ih b
    | pred n ih =>
      have h1 := iteratedFDerivWithin_torusFamilyDom_add_shift (k := k)
        (f := fun q => V.vec q - W.vec q) (c := (0, 0, 1)) rfl
        (fun ⟨l, u, v⟩ => by simpa [Prod.add_def] using SmoothTorusFamily.vec_sub_periodic_x V W l u v)
        (lam, a, b + (-(n : ℝ) - 1))
      have heq1 : (lam, a, b + (-(n : ℝ) - 1)) + (0, 0, 1) = (lam, a, b + (↑(-(n : ℤ)) : ℝ)) := by
        ext <;> simp; ring
      have heq2 : b + (↑(-(n : ℤ) - 1) : ℝ) = b + (-(n : ℝ) - 1) := by push_cast; ring
      rw [heq2, ← h1, heq1, ih]
  have hred : iteratedFDerivWithin ℝ k (fun q => V.vec q - W.vec q) torusFamilyDom (lam, t, x) =
      iteratedFDerivWithin ℝ k (fun q => V.vec q - W.vec q) torusFamilyDom (lam, Int.fract t, Int.fract x) := by
    have ht : Int.fract t = t + ((-⌊t⌋ : ℤ) : ℝ) := by simp [Int.fract, sub_eq_add_neg]
    have hx : Int.fract x = x + ((-⌊x⌋ : ℤ) : ℝ) := by simp [Int.fract, sub_eq_add_neg]
    rw [ht, hx, hper_x, hper_t]
  rw [hred]
  have hmem : (lam, Int.fract t, Int.fract x) ∈ torusUnitCube :=
    ⟨hlam, ⟨⟨Int.fract_nonneg t, le_of_lt (Int.fract_lt_one t)⟩,
      ⟨Int.fract_nonneg x, le_of_lt (Int.fract_lt_one x)⟩⟩⟩
  exact le_csSup (ckNorm_bddAbove k V W) ⟨_, hmem, rfl⟩

/-- Uniform limits of derivatives on a convex set `s` pass `HasFDerivWithinAt` via FTC on line segments. -/
lemma hasFDerivWithinAt_of_tendstoUniformlyOn_convex
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {s : Set E} (hs_conv : Convex ℝ s)
    {F : ℕ → E → G} {F' : ℕ → E → (E →L[ℝ] G)}
    {f : E → G} {f' : E → (E →L[ℝ] G)}
    (hF_diff : ∀ n, ∀ x ∈ s, HasFDerivWithinAt (F n) (F' n x) s x)
    (hF'_cont : ∀ n, ContinuousOn (F' n) s)
    (hF_lim : ∀ x ∈ s, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hF'_unif : TendstoUniformlyOn F' f' atTop s) :
    ContinuousOn f' s ∧ ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x := by
  have hf'_cont : ContinuousOn f' s := hF'_unif.continuousOn (Filter.Eventually.of_forall hF'_cont).frequently
  refine ⟨hf'_cont, fun x hx => ?_⟩
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hc2 : 0 < c / 2 := half_pos hc
  -- By continuity of `f'` at `x` within `s`, pick `δ > 0` so `‖f' z - f' x‖ ≤ c / 2` for `z ∈ s ∩ ball x δ`:
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.continuousWithinAt_iff.mp (hf'_cont x hx) (c / 2) hc2
  filter_upwards [inter_mem_nhdsWithin s (Metric.ball_mem_nhds x hδ)] with y ⟨hy_s, hy_ball⟩
  -- For every `n`, apply FTC to `u ↦ F n (x + u • (y - x))` on `[0, 1]`:
  have hseg : ∀ u ∈ Icc (0 : ℝ) 1, x + u • (y - x) ∈ s := fun u hu => by
    have hrew : x + u • (y - x) = (1 - u) • x + u • y := by module
    rw [hrew]
    exact hs_conv hx hy_s (by linarith [hu.2]) hu.1 (by ring)
  have hFTC : ∀ n : ℕ, F n y - F n x =
      ∫ u in (0 : ℝ)..1, F' n (x + u • (y - x)) (y - x) := by
    intro n
    have hderiv : ∀ u ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun t : ℝ => F n (x + t • (y - x)))
          (F' n (x + u • (y - x)) (y - x)) (Icc 0 1) u := by
      intro u hu
      have h1 := hF_diff n (x + u • (y - x)) (hseg u hu)
      have h2 : HasDerivAt (fun t : ℝ => x + t • (y - x)) (y - x) u := by
        simpa only [one_smul] using ((hasDerivAt_id' u).smul_const (y - x)).const_add x
      have hcomp := h1.comp_hasDerivWithinAt u h2.hasDerivWithinAt (fun t ht => hseg t ht)
      exact hcomp
    have hcont_int : ContinuousOn (fun u : ℝ => F' n (x + u • (y - x)) (y - x)) (Icc 0 1) := by
      have hpath : ContinuousOn (fun u : ℝ => x + u • (y - x)) (Icc 0 1) :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      have h1 : ContinuousOn (fun u : ℝ => F' n (x + u • (y - x))) (Icc 0 1) :=
        (hF'_cont n).comp hpath hseg
      exact h1.clm_apply continuousOn_const
    have hcont_F : ContinuousOn (fun t : ℝ => F n (x + t • (y - x))) (Icc 0 1) :=
      fun u hu => (hderiv u hu).continuousWithinAt
    have hderiv_Ioo : ∀ u ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => F n (x + t • (y - x)))
          (F' n (x + u • (y - x)) (y - x)) u := fun u hu =>
      (hderiv u ⟨le_of_lt hu.1, le_of_lt hu.2⟩).hasDerivAt (Icc_mem_nhds hu.1 hu.2)
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont_F hderiv_Ioo
      (hcont_int.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) zero_le_one)
    simpa using hint.symm
  -- Pass `n → ∞` to get `f y - f x = ∫ u in 0..1, f' (x + u • (y - x)) (y - x)`:
  have hf_eq : f y - f x = ∫ u in (0 : ℝ)..1, f' (x + u • (y - x)) (y - x) := by
    have hcont_lim : ContinuousOn (fun u : ℝ => f' (x + u • (y - x)) (y - x)) (Icc 0 1) :=
      (hf'_cont.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn hseg).clm_apply
        continuousOn_const
    have hlim1 : Tendsto (fun n => F n y - F n x) atTop (𝓝 (f y - f x)) :=
      (hF_lim y hy_s).sub (hF_lim x hx)
    have hlim2 : Tendsto (fun n => ∫ u in (0 : ℝ)..1, F' n (x + u • (y - x)) (y - x))
        atTop (𝓝 (∫ u in (0 : ℝ)..1, f' (x + u • (y - x)) (y - x))) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hε' : 0 < ε / (‖y - x‖ + 1) := div_pos hε (by positivity)
      have hev := (Metric.tendstoUniformlyOn_iff.mp hF'_unif) (ε / (‖y - x‖ + 1)) hε'
      filter_upwards [hev] with n hn
      rw [dist_eq_norm]
      have hcont_n : ContinuousOn (fun u : ℝ => F' n (x + u • (y - x)) (y - x)) (Icc 0 1) :=
        ((hF'_cont n).comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn hseg).clm_apply
          continuousOn_const
      rw [← intervalIntegral.integral_sub (hcont_n.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) zero_le_one)
        (hcont_lim.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) zero_le_one)]
      have hbound : ‖∫ u in (0 : ℝ)..1, (F' n (x + u • (y - x)) (y - x) - f' (x + u • (y - x)) (y - x))‖ ≤
          (ε / (‖y - x‖ + 1)) * ‖y - x‖ * |1 - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
        rw [uIoc_of_le zero_le_one] at hu
        have huIcc : u ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt hu.1, hu.2⟩
        have hdist := hn (x + u • (y - x)) (hseg u huIcc)
        rw [dist_comm, dist_eq_norm] at hdist
        calc ‖F' n (x + u • (y - x)) (y - x) - f' (x + u • (y - x)) (y - x)‖
            = ‖(F' n (x + u • (y - x)) - f' (x + u • (y - x))) (y - x)‖ := rfl
          _ ≤ ‖F' n (x + u • (y - x)) - f' (x + u • (y - x))‖ * ‖y - x‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (ε / (‖y - x‖ + 1)) * ‖y - x‖ := mul_le_mul_of_nonneg_right (le_of_lt hdist) (norm_nonneg _)
      have hlt : (ε / (‖y - x‖ + 1)) * ‖y - x‖ * |1 - 0| < ε := by
        simp only [sub_zero, abs_one, mul_one]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg (y - x)]
      exact lt_of_le_of_lt hbound hlt
    exact tendsto_nhds_unique hlim1 (hlim2.congr fun n => (hFTC n).symm)
  -- Bound `‖f y - f x - f' x (y - x)‖ ≤ (c / 2) * ‖y - x‖ ≤ c * ‖y - x‖`:
  have hcont_lim : ContinuousOn (fun u : ℝ => f' (x + u • (y - x)) (y - x)) (Icc 0 1) :=
    (hf'_cont.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn hseg).clm_apply
      continuousOn_const
  rw [hf_eq]
  have hconst_int : f' x (y - x) = ∫ _u in (0 : ℝ)..1, f' x (y - x) := by
    simp [intervalIntegral.integral_const]
  rw [hconst_int, ← intervalIntegral.integral_sub
    (hcont_lim.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) zero_le_one)
    intervalIntegrable_const]
  have hbound : ‖∫ u in (0 : ℝ)..1, (f' (x + u • (y - x)) (y - x) - f' x (y - x))‖ ≤
      (c / 2) * ‖y - x‖ * |1 - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
    rw [uIoc_of_le zero_le_one] at hu
    have huIcc : u ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt hu.1, hu.2⟩
    have hdist_u : dist (x + u • (y - x)) x < δ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg huIcc.1]
      have hy_d : ‖y - x‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hy_ball
      nlinarith [norm_nonneg (y - x), huIcc.2]
    have hf'_close : ‖f' (x + u • (y - x)) - f' x‖ < c / 2 := by
      simpa [dist_eq_norm] using hδ_prop (hseg u huIcc) hdist_u
    calc ‖f' (x + u • (y - x)) (y - x) - f' x (y - x)‖
        = ‖(f' (x + u • (y - x)) - f' x) (y - x)‖ := rfl
      _ ≤ ‖f' (x + u • (y - x)) - f' x‖ * ‖y - x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (c / 2) * ‖y - x‖ := mul_le_mul_of_nonneg_right (le_of_lt hf'_close) (norm_nonneg _)
  simp only [sub_zero, abs_one, mul_one] at hbound
  nlinarith [norm_nonneg (y - x)]

/-- `SmoothTorusFamily` is a complete metric space (hence a Baire space). -/
noncomputable instance : CompleteSpace SmoothTorusFamily := by
  refine Metric.complete_of_cauchySeq_tendsto fun V hV => ?_
  -- Step 1: For every `k : ℕ`, `iteratedFDerivWithin ℝ k (V n).vec torusFamilyDom` is uniformly
  -- Cauchy on `torusFamilyDom`, hence converges uniformly to a limit `G k` on `torusFamilyDom`!
  have hck_cauchy : ∀ k : ℕ, ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      SmoothTorusFamily.ckNorm k (V m) (V n) < ε := by
    intro k ε hε
    set δ := (1 / 2 : ℝ) ^ k * min 1 (ε / 2)
    have hδ : 0 < δ := mul_pos (by positivity) (lt_min zero_lt_one (half_pos hε))
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hV δ hδ
    refine ⟨N, fun m hm n hn => ?_⟩
    have hdist : dist (V m) (V n) < δ := hN m hm n hn
    have hterm : (1 / 2 : ℝ) ^ k * min 1 (SmoothTorusFamily.ckNorm k (V m) (V n)) ≤ dist (V m) (V n) :=
      (SmoothTorusFamily.summable_frechetDist (V m) (V n)).le_tsum k
        (fun j _ => mul_nonneg (by positivity) (le_min zero_le_one (SmoothTorusFamily.ckNorm_nonneg j _ _)))
    have hmin_lt : min 1 (SmoothTorusFamily.ckNorm k (V m) (V n)) < min 1 (ε / 2) := by
      have hlt : (1 / 2 : ℝ) ^ k * min 1 (SmoothTorusFamily.ckNorm k (V m) (V n)) <
          (1 / 2 : ℝ) ^ k * min 1 (ε / 2) := lt_of_le_of_lt hterm hdist
      exact lt_of_mul_lt_mul_left hlt (by positivity)
    have hlt1 : min 1 (SmoothTorusFamily.ckNorm k (V m) (V n)) < 1 :=
      lt_of_lt_of_le hmin_lt (min_le_left _ _)
    have hlt2 : min 1 (SmoothTorusFamily.ckNorm k (V m) (V n)) < ε / 2 :=
      lt_of_lt_of_le hmin_lt (min_le_right _ _)
    rcases min_choice 1 (SmoothTorusFamily.ckNorm k (V m) (V n)) with h1 | h2
    · linarith
    · linarith
  have hiter_sub : ∀ (k m n : ℕ) (p : ℝ × ℝ × ℝ), p ∈ torusFamilyDom →
      iteratedFDerivWithin ℝ k (fun q => (V m).vec q - (V n).vec q) torusFamilyDom p =
      iteratedFDerivWithin ℝ k (V m).vec torusFamilyDom p -
      iteratedFDerivWithin ℝ k (V n).vec torusFamilyDom p := by
    intro k m n p hp
    have h1 : ContDiffOn ℝ k (V m).vec torusFamilyDom := (V m).smooth.of_le (by exact_mod_cast le_top)
    have h2 : ContDiffOn ℝ k (V n).vec torusFamilyDom := (V n).smooth.of_le (by exact_mod_cast le_top)
    exact iteratedFDerivWithin_sub_apply (h1 p hp) (h2 p hp) uniqueDiffOn_torusFamilyDom hp
  have hunif_exists : ∀ k : ℕ,
      ∃ G : (ℝ × ℝ × ℝ) → ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × ℝ × ℝ) (ℝ × ℝ),
        TendstoUniformlyOn (fun n => iteratedFDerivWithin ℝ k (V n).vec torusFamilyDom) G atTop torusFamilyDom := by
    intro k
    have hcauchy_pt : ∀ p ∈ torusFamilyDom,
        CauchySeq (fun n => iteratedFDerivWithin ℝ k (V n).vec torusFamilyDom p) := by
      intro p hp
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := hck_cauchy k ε hε
      refine ⟨N, fun m hm n hn => ?_⟩
      rw [dist_eq_norm, ← hiter_sub k m n p hp]
      exact lt_of_le_of_lt (SmoothTorusFamily.norm_iteratedFDerivWithin_le_ckNorm k (V m) (V n) hp) (hN m hm n hn)
    choose G hG using fun p : {p // p ∈ torusFamilyDom} => cauchySeq_tendsto_of_complete (hcauchy_pt p.1 p.2)
    let Gfull : (ℝ × ℝ × ℝ) → ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × ℝ × ℝ) (ℝ × ℝ) :=
      fun p => if hp : p ∈ torusFamilyDom then G ⟨p, hp⟩ else 0
    refine ⟨Gfull, Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := hck_cauchy k (ε / 2) (half_pos hε)
    rw [eventually_atTop]
    refine ⟨N, fun n hn p hp => ?_⟩
    have hlim_p : Tendsto (fun m => iteratedFDerivWithin ℝ k (V m).vec torusFamilyDom p) atTop (𝓝 (Gfull p)) := by
      simpa [Gfull, hp] using hG ⟨p, hp⟩
    have hle : dist (Gfull p) (iteratedFDerivWithin ℝ k (V n).vec torusFamilyDom p) ≤ ε / 2 := by
      refine le_of_tendsto (hlim_p.dist tendsto_const_nhds) ?_
      rw [eventually_atTop]
      refine ⟨N, fun m hm => ?_⟩
      rw [dist_eq_norm, ← hiter_sub k m n p hp]
      exact le_of_lt (lt_of_le_of_lt (SmoothTorusFamily.norm_iteratedFDerivWithin_le_ckNorm k (V m) (V n) hp) (hN m hm n hn))
    linarith
  choose G hG_unif using hunif_exists
  -- Define limit vector field `vecLim p`:
  let vecLim : ℝ × ℝ × ℝ → ℝ × ℝ :=
    fun p => if p ∈ torusFamilyDom then G 0 p Fin.elim0 else 0
  have hvecLim_unif : TendstoUniformlyOn (fun n => (V n).vec) vecLim atTop torusFamilyDom := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hG_unif 0) ε hε] with n hn p hp
    have h1 := hn p hp
    have h0 : iteratedFDerivWithin ℝ 0 (V n).vec torusFamilyDom p Fin.elim0 = (V n).vec p := by
      simp [iteratedFDerivWithin_zero_apply]
    have h2 : dist (G 0 p Fin.elim0) (iteratedFDerivWithin ℝ 0 (V n).vec torusFamilyDom p Fin.elim0) ≤
        dist (G 0 p) (iteratedFDerivWithin ℝ 0 (V n).vec torusFamilyDom p) := by
      rw [dist_eq_norm, dist_eq_norm]
      have := ContinuousMultilinearMap.le_opNorm (G 0 p - iteratedFDerivWithin ℝ 0 (V n).vec torusFamilyDom p) Fin.elim0
      simpa using this
    simpa [vecLim, hp, h0] using lt_of_le_of_lt h2 h1
  -- Prove by induction on `k` that `iteratedFDerivWithin ℝ k vecLim torusFamilyDom = G k` on
  -- `torusFamilyDom`, AND for every `k` it is differentiable on `torusFamilyDom`!
  have hG_eq : ∀ k : ℕ, EqOn (iteratedFDerivWithin ℝ k vecLim torusFamilyDom) (G k) torusFamilyDom := by
    intro k
    induction k with
    | zero =>
      intro p hp
      apply ContinuousMultilinearMap.ext
      intro v
      have hv : v = Fin.elim0 := funext fun i => i.elim0
      subst hv
      simp [iteratedFDerivWithin_zero_apply, vecLim, hp]
    | succ k ih =>
      let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => ℝ × ℝ × ℝ) (ℝ × ℝ)
      have hF_diff : ∀ n : ℕ, ∀ p ∈ torusFamilyDom,
          HasFDerivWithinAt (iteratedFDerivWithin ℝ k (V n).vec torusFamilyDom)
            (e (iteratedFDerivWithin ℝ (k + 1) (V n).vec torusFamilyDom p)) torusFamilyDom p := by
        intro n p hp
        have hhas := ((V n).smooth.differentiableOn_iteratedFDerivWithin (m := k) (by simp)
          uniqueDiffOn_torusFamilyDom p hp).hasFDerivWithinAt
        have heq_f : fderivWithin ℝ (iteratedFDerivWithin ℝ k (V n).vec torusFamilyDom) torusFamilyDom p =
            e (iteratedFDerivWithin ℝ (k + 1) (V n).vec torusFamilyDom p) := by
          apply ContinuousLinearMap.ext; intro v
          apply ContinuousMultilinearMap.ext; intro m
          simp [e, iteratedFDerivWithin_succ_apply_left]
        rwa [heq_f] at hhas
      have hF'_cont : ∀ n : ℕ, ContinuousOn
          (fun p => e (iteratedFDerivWithin ℝ (k + 1) (V n).vec torusFamilyDom p)) torusFamilyDom := fun n =>
        e.continuous.comp_continuousOn
          ((V n).smooth.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) uniqueDiffOn_torusFamilyDom)
      have hF_lim : ∀ p ∈ torusFamilyDom,
          Tendsto (fun n => iteratedFDerivWithin ℝ k (V n).vec torusFamilyDom p) atTop (𝓝 (G k p)) := fun p hp =>
        (hG_unif k).tendsto_at hp
      have hF'_unif : TendstoUniformlyOn
          (fun n p => e (iteratedFDerivWithin ℝ (k + 1) (V n).vec torusFamilyDom p))
          (fun p => e (G (k + 1) p)) atTop torusFamilyDom :=
        e.isometry.uniformContinuous.comp_tendstoUniformlyOn (hG_unif (k + 1))
      obtain ⟨_, hG_has⟩ := hasFDerivWithinAt_of_tendstoUniformlyOn_convex torusFamilyDom_convex
        hF_diff hF'_cont hF_lim hF'_unif
      intro p hp
      have hhas_vec : HasFDerivWithinAt (iteratedFDerivWithin ℝ k vecLim torusFamilyDom)
          (e (G (k + 1) p)) torusFamilyDom p :=
        (hG_has p hp).congr (fun q hq => ih hq) (ih hp)
      have hfderiv : fderivWithin ℝ (iteratedFDerivWithin ℝ k vecLim torusFamilyDom) torusFamilyDom p =
          e (G (k + 1) p) := hhas_vec.fderivWithin (uniqueDiffOn_torusFamilyDom p hp)
      apply ContinuousMultilinearMap.ext; intro m
      have h1 := iteratedFDerivWithin_succ_apply_left (𝕜 := ℝ) (n := k) (f := vecLim)
        (s := torusFamilyDom) (x := p) m
      rw [hfderiv] at h1
      simpa [e] using h1
  have hdiff_all : ∀ k : ℕ, DifferentiableOn ℝ (iteratedFDerivWithin ℝ k vecLim torusFamilyDom) torusFamilyDom := by
    intro k
    let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => ℝ × ℝ × ℝ) (ℝ × ℝ)
    have hF_diff : ∀ n : ℕ, ∀ p ∈ torusFamilyDom,
        HasFDerivWithinAt (iteratedFDerivWithin ℝ k (V n).vec torusFamilyDom)
          (e (iteratedFDerivWithin ℝ (k + 1) (V n).vec torusFamilyDom p)) torusFamilyDom p := by
      intro n p hp
      have hhas := ((V n).smooth.differentiableOn_iteratedFDerivWithin (m := k) (by simp)
        uniqueDiffOn_torusFamilyDom p hp).hasFDerivWithinAt
      have heq_f : fderivWithin ℝ (iteratedFDerivWithin ℝ k (V n).vec torusFamilyDom) torusFamilyDom p =
          e (iteratedFDerivWithin ℝ (k + 1) (V n).vec torusFamilyDom p) := by
        apply ContinuousLinearMap.ext; intro v
        apply ContinuousMultilinearMap.ext; intro m
        simp [e, iteratedFDerivWithin_succ_apply_left]
      rwa [heq_f] at hhas
    have hF'_cont : ∀ n : ℕ, ContinuousOn
        (fun p => e (iteratedFDerivWithin ℝ (k + 1) (V n).vec torusFamilyDom p)) torusFamilyDom := fun n =>
      e.continuous.comp_continuousOn
        ((V n).smooth.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) uniqueDiffOn_torusFamilyDom)
    have hF_lim : ∀ p ∈ torusFamilyDom,
        Tendsto (fun n => iteratedFDerivWithin ℝ k (V n).vec torusFamilyDom p) atTop (𝓝 (G k p)) := fun p hp =>
      (hG_unif k).tendsto_at hp
    have hF'_unif : TendstoUniformlyOn
        (fun n p => e (iteratedFDerivWithin ℝ (k + 1) (V n).vec torusFamilyDom p))
        (fun p => e (G (k + 1) p)) atTop torusFamilyDom :=
      e.isometry.uniformContinuous.comp_tendstoUniformlyOn (hG_unif (k + 1))
    obtain ⟨_, hG_has⟩ := hasFDerivWithinAt_of_tendstoUniformlyOn_convex torusFamilyDom_convex
      hF_diff hF'_cont hF_lim hF'_unif
    intro p hp
    exact ((hG_has p hp).congr (fun q hq => hG_eq k hq) (hG_eq k hp)).differentiableWithinAt
  have hsmooth_lim : ContDiffOn ℝ ∞ vecLim torusFamilyDom :=
    contDiffOn_of_differentiableOn (n := (⊤ : ℕ∞)) fun k _ => hdiff_all k
  have hsmooth_ind : ∀ k : ℕ, ContDiffOn ℝ k vecLim torusFamilyDom ∧
      EqOn (iteratedFDerivWithin ℝ k vecLim torusFamilyDom) (G k) torusFamilyDom := fun k =>
    ⟨hsmooth_lim.of_le (by exact_mod_cast le_top), hG_eq k⟩
  -- Periodicity and zero_outside of `vecLim`:
  have hper_t_lim : ∀ lam t x, vecLim (lam, t + 1, x) = vecLim (lam, t, x) := by
    intro lam t x
    by_cases hlam : lam ∈ Icc (0 : ℝ) 1
    · have hp1 : (lam, t + 1, x) ∈ torusFamilyDom := ⟨hlam, trivial⟩
      have hp0 : (lam, t, x) ∈ torusFamilyDom := ⟨hlam, trivial⟩
      have h1 := hvecLim_unif.tendsto_at hp1
      have h0 := hvecLim_unif.tendsto_at hp0
      have heq : (fun n => (V n).vec (lam, t + 1, x)) = (fun n => (V n).vec (lam, t, x)) :=
        funext fun n => (V n).periodic_t lam t x
      rw [heq] at h1
      exact tendsto_nhds_unique h1 h0
    · rw [Set.mem_Icc] at hlam; simp [vecLim, torusFamilyDom, hlam]
  have hper_x_lim : ∀ lam t x, vecLim (lam, t, x + 1) = vecLim (lam, t, x) := by
    intro lam t x
    by_cases hlam : lam ∈ Icc (0 : ℝ) 1
    · have hp1 : (lam, t, x + 1) ∈ torusFamilyDom := ⟨hlam, trivial⟩
      have hp0 : (lam, t, x) ∈ torusFamilyDom := ⟨hlam, trivial⟩
      have h1 := hvecLim_unif.tendsto_at hp1
      have h0 := hvecLim_unif.tendsto_at hp0
      have heq : (fun n => (V n).vec (lam, t, x + 1)) = (fun n => (V n).vec (lam, t, x)) :=
        funext fun n => (V n).periodic_x lam t x
      rw [heq] at h1
      exact tendsto_nhds_unique h1 h0
    · rw [Set.mem_Icc] at hlam; simp [vecLim, torusFamilyDom, hlam]
  let Vlim : SmoothTorusFamily :=
    { vec := vecLim
      smooth := hsmooth_lim
      periodic_t := hper_t_lim
      periodic_x := hper_x_lim
      zero_outside := fun lam t x hlam => by
        rw [Set.mem_Icc] at hlam; simp [vecLim, torusFamilyDom, hlam] }
  refine ⟨Vlim, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  -- Choose `K : ℕ` so tail `∑_{k ≥ K} (1/2)^k < ε / 2`:
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < ε / 4 by linarith) (show (1 / 2 : ℝ) < 1 by norm_num)
  -- For each `k < K`, choose `N_k` so `ckNorm k (V n) Vlim < ε / 4` for `n ≥ N_k`:
  have hck_lim : ∀ k : ℕ, ∃ Nk : ℕ, ∀ n ≥ Nk, SmoothTorusFamily.ckNorm k (V n) Vlim < ε / 4 := by
    intro k
    obtain ⟨Nk, hNk⟩ := (Metric.tendstoUniformlyOn_iff.mp (hG_unif k) (ε / 8) (by linarith)).exists_forall_of_atTop
    refine ⟨Nk, fun n hn => ?_⟩
    have hle : SmoothTorusFamily.ckNorm k (V n) Vlim ≤ ε / 8 := by
      unfold SmoothTorusFamily.ckNorm
      apply csSup_le (torusUnitCube_nonempty.image _)
      rintro _ ⟨p, hp, rfl⟩
      dsimp only
      have hpD : p ∈ torusFamilyDom := torusUnitCube_subset_dom hp
      have h1 : ContDiffOn ℝ k (V n).vec torusFamilyDom := (V n).smooth.of_le (by exact_mod_cast le_top)
      have h2 : ContDiffOn ℝ k Vlim.vec torusFamilyDom := Vlim.smooth.of_le (by exact_mod_cast le_top)
      change ‖iteratedFDerivWithin ℝ k ((V n).vec - Vlim.vec) torusFamilyDom p‖ ≤ ε / 8
      rw [iteratedFDerivWithin_sub_apply (h1 p hpD) (h2 p hpD) uniqueDiffOn_torusFamilyDom hpD,
        (hsmooth_ind k).2 hpD]
      have hd := hNk n hn p hpD
      rw [dist_comm, dist_eq_norm] at hd
      exact le_of_lt hd
    linarith
  choose Nf hNf using hck_lim
  let Nmax : ℕ := (Finset.range K).sup Nf
  refine ⟨Nmax, fun n hn => ?_⟩
  -- Split `frechetDist (V n) Vlim = ∑_{k < K} ... + ∑_{k ≥ K} ... < ε / 2 + ε / 2 = ε`:
  change SmoothTorusFamily.frechetDist (V n) Vlim < ε
  unfold SmoothTorusFamily.frechetDist
  let term : ℕ → ℝ := fun k => (1 / 2 : ℝ) ^ k * min 1 (SmoothTorusFamily.ckNorm k (V n) Vlim)
  have hsum : Summable term := SmoothTorusFamily.summable_frechetDist (V n) Vlim
  have hsplit : ∑' k : ℕ, term k = (∑ k ∈ Finset.range K, term k) + ∑' k : ℕ, term (k + K) :=
    (hsum.sum_add_tsum_nat_add K).symm
  rw [hsplit]
  have hhead : ∑ k ∈ Finset.range K, term k ≤ (ε / 4) * ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk_le : Nf k ≤ Nmax := Finset.le_sup (f := Nf) hk
    have hck : SmoothTorusFamily.ckNorm k (V n) Vlim < ε / 4 := hNf k n (le_trans hk_le hn)
    have hmin : min 1 (SmoothTorusFamily.ckNorm k (V n) Vlim) ≤ ε / 4 :=
      le_trans (min_le_right _ _) (le_of_lt hck)
    dsimp only [term]
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) k]
  have hgeom_sum : ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k ≤ 2 := by
    have h := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).sum_le_tsum
      (Finset.range K) (fun k _ => by positivity)
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h
    norm_num at h; exact h
  have htail : ∑' k : ℕ, term (k + K) ≤ 2 * (1 / 2 : ℝ) ^ K := by
    have hle : ∀ k : ℕ, term (k + K) ≤ (1 / 2 : ℝ) ^ K * (1 / 2 : ℝ) ^ k := fun k => by
      dsimp only [term]
      rw [pow_add, mul_comm ((1 / 2 : ℝ) ^ k)]
      calc (1 / 2 : ℝ) ^ K * (1 / 2 : ℝ) ^ k * min 1 (SmoothTorusFamily.ckNorm (k + K) (V n) Vlim)
          ≤ (1 / 2 : ℝ) ^ K * (1 / 2 : ℝ) ^ k * 1 := by
            gcongr; exact min_le_left _ _
        _ = (1 / 2 : ℝ) ^ K * (1 / 2 : ℝ) ^ k := mul_one _
    have hgeom : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ K * (1 / 2 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hts := (hsum.comp_injective (add_left_injective K)).tsum_le_tsum hle hgeom
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hts
    linarith
  nlinarith

noncomputable instance : BaireSpace SmoothTorusFamily :=
  BaireSpace.of_completelyPseudoMetrizable

/-! ## 2. Smooth 1D periodic ODE flow `odeFlow f t x₀` -/

/-- `C^k` smoothness of a parameter-dependent interval integral `p ↦ ∫ s in 0..p.1, g (s, p.2)`
for `g : ℝ × ℝ → ℝ` with `ContDiff ℝ k g`. -/
lemma contDiff_intervalIntegral_param : ∀ (k : ℕ) (g : ℝ × ℝ → ℝ),
    ContDiff ℝ k g → ContDiff ℝ k (fun p : ℝ × ℝ => ∫ s in (0 : ℝ)..p.1, g (s, p.2)) := by
  intro k
  induction k with
  | zero =>
    intro g hg
    rw [Nat.cast_zero, contDiff_zero] at hg ⊢
    rw [continuous_iff_continuousAt]
    rintro ⟨t₀, x₀⟩
    rw [Metric.continuousAt_iff]
    intro ε hε
    let K : Set (ℝ × ℝ) := Icc (min 0 t₀ - 1) (max 0 t₀ + 1) ×ˢ Icc (x₀ - 1) (x₀ + 1)
    have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
    obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hg.continuousOn
    set M' := max M 1
    have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    have huc := hK_comp.uniformContinuousOn_of_continuous hg.continuousOn
    have hT_pos : 0 < |t₀| + 1 := by positivity
    obtain ⟨δ₁, hδ₁, hδ₁_prop⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (2 * (|t₀| + 1))) (by positivity)
    set δ := min 1 (min δ₁ (ε / (2 * M')))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (lt_min hδ₁ (by positivity))
    refine ⟨δ, hδ_pos, fun ⟨t, x⟩ htx => ?_⟩
    have ht_lt : |t - t₀| < δ := by
      have h := le_max_left (dist t t₀) (dist x x₀)
      have hdist : dist (t, x) (t₀, x₀) = max (dist t t₀) (dist x x₀) := rfl
      rw [hdist] at htx
      simpa [Real.dist_eq] using lt_of_le_of_lt h htx
    have hx_lt : |x - x₀| < δ := by
      have h := le_max_right (dist t t₀) (dist x x₀)
      have hdist : dist (t, x) (t₀, x₀) = max (dist t t₀) (dist x x₀) := rfl
      rw [hdist] at htx
      simpa [Real.dist_eq] using lt_of_le_of_lt h htx
    have ht_lt1 : |t - t₀| < 1 := lt_of_lt_of_le ht_lt (min_le_left _ _)
    have hx_lt1 : |x - x₀| < 1 := lt_of_lt_of_le hx_lt (min_le_left _ _)
    have hx_ltδ1 : |x - x₀| < δ₁ := lt_of_lt_of_le hx_lt (le_trans (min_le_right _ _) (min_le_left _ _))
    have ht_ltM : |t - t₀| < ε / (2 * M') := lt_of_lt_of_le ht_lt (le_trans (min_le_right _ _) (min_le_right _ _))
    have hcont_t : ∀ y : ℝ, Continuous (fun s => g (s, y)) := fun y =>
      hg.comp (continuous_id.prodMk continuous_const)
    have hsplit : (∫ s in (0 : ℝ)..t, g (s, x)) - (∫ s in (0 : ℝ)..t₀, g (s, x₀)) =
        ((∫ s in (0 : ℝ)..t₀, g (s, x)) - (∫ s in (0 : ℝ)..t₀, g (s, x₀))) +
        ∫ s in t₀..t, g (s, x) := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        ((hcont_t x).intervalIntegrable (μ := MeasureTheory.volume) 0 t₀)
        ((hcont_t x).intervalIntegrable (μ := MeasureTheory.volume) t₀ t)
      linarith
    rw [Real.dist_eq, hsplit]
    have hp1 : |(∫ s in (0 : ℝ)..t₀, g (s, x)) - (∫ s in (0 : ℝ)..t₀, g (s, x₀))| < ε / 2 := by
      rw [← intervalIntegral.integral_sub
        ((hcont_t x).intervalIntegrable (μ := MeasureTheory.volume) 0 t₀)
        ((hcont_t x₀).intervalIntegrable (μ := MeasureTheory.volume) 0 t₀)]
      have hb : ‖∫ s in (0 : ℝ)..t₀, (g (s, x) - g (s, x₀))‖ ≤ (ε / (2 * (|t₀| + 1))) * |t₀ - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
        have hsIcc : s ∈ uIcc 0 t₀ := Ioc_subset_Icc_self hs
        have hsK1 : (s, x) ∈ K := ⟨⟨by linarith [hsIcc.1, min_le_left (0 : ℝ) t₀],
          by linarith [hsIcc.2, le_max_left (0 : ℝ) t₀]⟩, by rw [abs_lt] at hx_lt1; constructor <;> linarith⟩
        have hsK0 : (s, x₀) ∈ K := ⟨⟨by linarith [hsIcc.1, min_le_left (0 : ℝ) t₀],
          by linarith [hsIcc.2, le_max_left (0 : ℝ) t₀]⟩, ⟨by linarith, by linarith⟩⟩
        have hd : dist (s, x) (s, x₀) < δ₁ := by
          change max (dist s s) (dist x x₀) < δ₁
          rw [dist_self, max_eq_right dist_nonneg, Real.dist_eq]
          exact hx_ltδ1
        exact le_of_lt (by simpa [Real.dist_eq] using hδ₁_prop (s, x) hsK1 (s, x₀) hsK0 hd)
      rw [Real.norm_eq_abs, sub_zero] at hb
      have hlt : ε / (2 * (|t₀| + 1)) * |t₀| < ε / 2 := by
        rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [abs_nonneg t₀]
      exact lt_of_le_of_lt hb hlt
    have hp2 : |∫ s in t₀..t, g (s, x)| < ε / 2 := by
      have hb : ‖∫ s in t₀..t, g (s, x)‖ ≤ M' * |t - t₀| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
        have hsIcc : s ∈ uIcc t₀ t := Ioc_subset_Icc_self hs
        have hsK : (s, x) ∈ K := by
          rw [abs_lt] at ht_lt1 hx_lt1
          constructor
          · constructor
            · have := hsIcc.1; have := min_le_right (0 : ℝ) t₀
              rcases le_total t₀ t with hle | hle
              · rw [min_eq_left hle] at *; linarith
              · rw [min_eq_right hle] at *; linarith
            · have := hsIcc.2; have := le_max_right (0 : ℝ) t₀
              rcases le_total t₀ t with hle | hle
              · rw [max_eq_right hle] at *; linarith
              · rw [max_eq_left hle] at *; linarith
          · constructor <;> linarith
        exact le_trans (hM (s, x) hsK) (le_max_left M 1)
      rw [Real.norm_eq_abs] at hb
      have hlt : M' * |t - t₀| < ε / 2 := by
        have := mul_lt_mul_of_pos_left ht_ltM hM'_pos
        have heq : M' * (ε / (2 * M')) = ε / 2 := by field_simp [ne_of_gt hM'_pos]
        linarith
      exact lt_of_le_of_lt hb hlt
    calc |((∫ s in (0 : ℝ)..t₀, g (s, x)) - (∫ s in (0 : ℝ)..t₀, g (s, x₀))) + ∫ s in t₀..t, g (s, x)|
        ≤ |(∫ s in (0 : ℝ)..t₀, g (s, x)) - (∫ s in (0 : ℝ)..t₀, g (s, x₀))| + |∫ s in t₀..t, g (s, x)| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hp1 hp2
      _ = ε := add_halves ε
  | succ k ih =>
    intro g hg
    let gx : ℝ × ℝ → ℝ := fun p => deriv (fun y => g (p.1, y)) p.2
    have hgx_cd : ContDiff ℝ k gx := by
      have hfd : ContDiff ℝ k (fderiv ℝ g) :=
        ((contDiff_succ_iff_fderiv.mp hg).2.2)
      have heq : gx = fun p => fderiv ℝ g p (0, 1) := by
        funext ⟨s, y⟩
        have h1 : HasFDerivAt g (fderiv ℝ g (s, y)) (s, y) :=
          (hg.differentiable (by simp)).differentiableAt.hasFDerivAt
        have h2 : HasDerivAt (fun u : ℝ => (s, u)) ((0 : ℝ), (1 : ℝ)) y :=
          (hasDerivAt_const y s).prodMk (hasDerivAt_id y)
        exact (h1.comp_hasDerivAt y h2).deriv
      rw [heq]
      exact hfd.clm_apply contDiff_const
    have hF_has : ∀ p : ℝ × ℝ,
        HasFDerivAt (fun q : ℝ × ℝ => ∫ s in (0 : ℝ)..q.1, g (s, q.2))
          ((g p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (∫ s in (0 : ℝ)..p.1, gx (s, p.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      rintro ⟨t₀, x₀⟩
      rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro c hc
      let K : Set (ℝ × ℝ) := Icc (min 0 t₀ - 1) (max 0 t₀ + 1) ×ˢ Icc (x₀ - 1) (x₀ + 1)
      have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
      have hg_cont : Continuous g := hg.continuous
      have hgx_cont : Continuous gx := hgx_cd.continuous
      have huc_g := hK_comp.uniformContinuousOn_of_continuous hg_cont.continuousOn
      have huc_gx := hK_comp.uniformContinuousOn_of_continuous hgx_cont.continuousOn
      obtain ⟨δ₁, hδ₁, hδ₁_g⟩ := Metric.uniformContinuousOn_iff.mp huc_g (c / 3) (by positivity)
      obtain ⟨δ₂, hδ₂, hδ₂_gx⟩ := Metric.uniformContinuousOn_iff.mp huc_gx (c / (3 * (|t₀| + 1))) (by positivity)
      set δ := min 1 (min δ₁ δ₂)
      have hδ_pos : 0 < δ := lt_min zero_lt_one (lt_min hδ₁ hδ₂)
      filter_upwards [Metric.ball_mem_nhds (t₀, x₀) hδ_pos] with ⟨t, x⟩ htx
      have ht_lt : |t - t₀| < δ := by
        have h : dist t t₀ ≤ dist (t, x) (t₀, x₀) := le_max_left _ _
        simpa [Real.dist_eq] using lt_of_le_of_lt h htx
      have hx_lt : |x - x₀| < δ := by
        have h : dist x x₀ ≤ dist (t, x) (t₀, x₀) := le_max_right _ _
        simpa [Real.dist_eq] using lt_of_le_of_lt h htx
      have ht_le_n : |t - t₀| ≤ ‖((t, x) : ℝ × ℝ) - (t₀, x₀)‖ := by
        simp [Real.norm_eq_abs]
      have hx_le_n : |x - x₀| ≤ ‖((t, x) : ℝ × ℝ) - (t₀, x₀)‖ := by
        simp [Real.norm_eq_abs]
      have hcont_t : ∀ y : ℝ, Continuous (fun s => g (s, y)) := fun y =>
        hg_cont.comp (continuous_id.prodMk continuous_const)
      have hcont_gx : Continuous (fun s => gx (s, x₀)) :=
        hgx_cont.comp (continuous_id.prodMk continuous_const)
      -- Split difference into `t`-increment and `x`-increment!
      have hsplit : (∫ s in (0 : ℝ)..t, g (s, x)) - (∫ s in (0 : ℝ)..t₀, g (s, x₀)) -
          (g (t₀, x₀) * (t - t₀) + (∫ s in (0 : ℝ)..t₀, gx (s, x₀)) * (x - x₀)) =
          (∫ s in t₀..t, (g (s, x) - g (t₀, x₀))) +
          (∫ s in (0 : ℝ)..t₀, (g (s, x) - g (s, x₀) - gx (s, x₀) * (x - x₀))) := by
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          ((hcont_t x).intervalIntegrable (μ := MeasureTheory.volume) 0 t₀)
          ((hcont_t x).intervalIntegrable (μ := MeasureTheory.volume) t₀ t)
        have hsub1 := intervalIntegral.integral_sub
          ((hcont_t x).intervalIntegrable (μ := MeasureTheory.volume) t₀ t)
          (intervalIntegrable_const (c := g (t₀, x₀)))
        have hsub2 := intervalIntegral.integral_sub
          (((hcont_t x).sub (hcont_t x₀)).intervalIntegrable (μ := MeasureTheory.volume) 0 t₀)
          ((hcont_gx.mul (continuous_const (y := x - x₀))).intervalIntegrable (μ := MeasureTheory.volume) 0 t₀)
        have hsub3 := intervalIntegral.integral_sub
          ((hcont_t x).intervalIntegrable (μ := MeasureTheory.volume) 0 t₀)
          ((hcont_t x₀).intervalIntegrable (μ := MeasureTheory.volume) 0 t₀)
        rw [intervalIntegral.integral_const, smul_eq_mul] at hsub1
        dsimp only [Pi.sub_apply, Pi.mul_apply] at hsub2
        rw [intervalIntegral.integral_mul_const] at hsub2
        linarith
      change ‖(∫ s in (0 : ℝ)..t, g (s, x)) - (∫ s in (0 : ℝ)..t₀, g (s, x₀)) -
          (g (t₀, x₀) * (t - t₀) + (∫ s in (0 : ℝ)..t₀, gx (s, x₀)) * (x - x₀))‖ ≤
          c * ‖((t, x) : ℝ × ℝ) - (t₀, x₀)‖
      rw [hsplit]
      have hp1 : ‖∫ s in t₀..t, (g (s, x) - g (t₀, x₀))‖ ≤ (c / 3) * |t - t₀| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
        have hsIcc : s ∈ uIcc t₀ t := Ioc_subset_Icc_self hs
        have hs_dist : |s - t₀| < δ := by
          rcases le_total t₀ t with hle | hle
          · rw [uIcc_of_le hle] at hsIcc
            rw [abs_of_nonneg (sub_nonneg.mpr hsIcc.1)]
            have ht' : t - t₀ < δ := by rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at ht_lt
            linarith [hsIcc.2]
          · rw [uIcc_of_ge hle] at hsIcc
            rw [abs_of_nonpos (sub_nonpos.mpr hsIcc.2)]
            have ht_neg : t₀ - t < δ := by rwa [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at ht_lt
            linarith [hsIcc.1]
        have ht_lt1 : |t - t₀| < 1 := lt_of_lt_of_le ht_lt (min_le_left _ _)
        have hx_lt1 : |x - x₀| < 1 := lt_of_lt_of_le hx_lt (min_le_left _ _)
        have hsK : (s, x) ∈ K := by
          have hs1 : |s - t₀| < 1 := lt_of_lt_of_le hs_dist (min_le_left _ _)
          rw [abs_lt] at hs1 hx_lt1
          exact ⟨⟨by linarith [min_le_right (0 : ℝ) t₀], by linarith [le_max_right (0 : ℝ) t₀]⟩,
            ⟨by linarith, by linarith⟩⟩
        have h0K : (t₀, x₀) ∈ K :=
          ⟨⟨by linarith [min_le_right (0 : ℝ) t₀], by linarith [le_max_right (0 : ℝ) t₀]⟩,
            ⟨by linarith, by linarith⟩⟩
        have hd : dist (s, x) (t₀, x₀) < δ₁ := by
          change max (dist s t₀) (dist x x₀) < δ₁
          rw [max_lt_iff]
          exact ⟨by simpa [Real.dist_eq] using lt_of_lt_of_le hs_dist (le_trans (min_le_right _ _) (min_le_left _ _)),
            by simpa [Real.dist_eq] using lt_of_lt_of_le hx_lt (le_trans (min_le_right _ _) (min_le_left _ _))⟩
        have hdg := hδ₁_g (s, x) hsK (t₀, x₀) h0K hd
        rw [Real.dist_eq] at hdg
        simpa [Real.norm_eq_abs] using le_of_lt hdg
      have hp2 : ‖∫ s in (0 : ℝ)..t₀, (g (s, x) - g (s, x₀) - gx (s, x₀) * (x - x₀))‖ ≤
          (c / (3 * (|t₀| + 1))) * |x - x₀| * |t₀ - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
        have hsIcc : s ∈ uIcc 0 t₀ := Ioc_subset_Icc_self hs
        let φ : ℝ → ℝ := fun y => g (s, y) - gx (s, x₀) * y
        have hφ_d : ∀ y : ℝ, HasDerivAt φ (gx (s, y) - gx (s, x₀)) y := fun y => by
          have h1 : HasFDerivAt g (fderiv ℝ g (s, y)) (s, y) :=
            (hg.differentiable (by simp)).differentiableAt.hasFDerivAt
          have h2 : HasDerivAt (fun u : ℝ => (s, u)) ((0 : ℝ), (1 : ℝ)) y :=
            (hasDerivAt_const y s).prodMk (hasDerivAt_id y)
          have h3 : HasDerivAt (fun u : ℝ => g (s, u)) (gx (s, y)) y := by
            have hcomp : HasDerivAt (fun u : ℝ => g (s, u)) (fderiv ℝ g (s, y) (0, 1)) y :=
              h1.comp_hasDerivAt y h2
            simpa only [gx, hcomp.deriv] using hcomp
          exact h3.sub (by simpa using (hasDerivAt_id y).const_mul (gx (s, x₀)))
        have hφ_bound : ∀ y ∈ uIcc x₀ x, ‖gx (s, y) - gx (s, x₀)‖ ≤ c / (3 * (|t₀| + 1)) := by
          intro y hy
          have hy_dist : |y - x₀| < δ := by
            rcases le_total x₀ x with hle | hle
            · rw [uIcc_of_le hle] at hy
              rw [abs_of_nonneg (sub_nonneg.mpr hy.1)]
              have hx' : x - x₀ < δ := by rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hx_lt
              linarith [hy.2]
            · rw [uIcc_of_ge hle] at hy
              rw [abs_of_nonpos (sub_nonpos.mpr hy.2)]
              have hx_neg : x₀ - x < δ := by rwa [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at hx_lt
              linarith [hy.1]
          have hy_lt1 : |y - x₀| < 1 := lt_of_lt_of_le hy_dist (min_le_left _ _)
          have hsK1 : (s, y) ∈ K := ⟨⟨by linarith [hsIcc.1, min_le_left (0 : ℝ) t₀],
            by linarith [hsIcc.2, le_max_left (0 : ℝ) t₀]⟩, by rw [abs_lt] at hy_lt1; constructor <;> linarith⟩
          have hsK0 : (s, x₀) ∈ K := ⟨⟨by linarith [hsIcc.1, min_le_left (0 : ℝ) t₀],
            by linarith [hsIcc.2, le_max_left (0 : ℝ) t₀]⟩, ⟨by linarith, by linarith⟩⟩
          have hd : dist (s, y) (s, x₀) < δ₂ := by
            change max (dist s s) (dist y x₀) < δ₂
            rw [dist_self, max_eq_right dist_nonneg, Real.dist_eq]
            exact lt_of_lt_of_le hy_dist (le_trans (min_le_right _ _) (min_le_right _ _))
          have hdg := hδ₂_gx (s, y) hsK1 (s, x₀) hsK0 hd
          rw [Real.dist_eq] at hdg
          simpa [Real.norm_eq_abs] using le_of_lt hdg
        have hmvt : ‖φ x - φ x₀‖ ≤ (c / (3 * (|t₀| + 1))) * ‖x - x₀‖ := by
          rcases le_total x₀ x with hle | hle
          · exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
              (fun y _ => (hφ_d y).hasDerivWithinAt)
              (fun y hy => hφ_bound y (uIcc_of_le hle ▸ hy))
              (convex_Icc x₀ x) (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle)
          · have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
              (fun y _ => (hφ_d y).hasDerivWithinAt)
              (fun y hy => hφ_bound y (uIcc_of_ge hle ▸ hy))
              (convex_Icc x x₀) (right_mem_Icc.mpr hle) (left_mem_Icc.mpr hle)
            simpa [norm_sub_rev] using h
        have hrew : φ x - φ x₀ = g (s, x) - g (s, x₀) - gx (s, x₀) * (x - x₀) := by dsimp only [φ]; ring
        rw [hrew] at hmvt
        simpa [Real.norm_eq_abs] using hmvt
      have hp2' : ‖∫ s in (0 : ℝ)..t₀, (g (s, x) - g (s, x₀) - gx (s, x₀) * (x - x₀))‖ ≤ (c / 3) * |x - x₀| := by
        rw [sub_zero] at hp2
        have hrat : |t₀| / (|t₀| + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        have hrew : c / (3 * (|t₀| + 1)) * |x - x₀| * |t₀| = (c / 3) * |x - x₀| * (|t₀| / (|t₀| + 1)) := by
          field_simp
        rw [hrew] at hp2
        nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ c / 3) (abs_nonneg (x - x₀))]
      calc ‖(∫ s in t₀..t, (g (s, x) - g (t₀, x₀))) +
              (∫ s in (0 : ℝ)..t₀, (g (s, x) - g (s, x₀) - gx (s, x₀) * (x - x₀)))‖
          ≤ ‖∫ s in t₀..t, (g (s, x) - g (t₀, x₀))‖ +
            ‖∫ s in (0 : ℝ)..t₀, (g (s, x) - g (s, x₀) - gx (s, x₀) * (x - x₀))‖ := norm_add_le _ _
        _ ≤ (c / 3) * |t - t₀| + (c / 3) * |x - x₀| := add_le_add hp1 hp2'
        _ ≤ (c / 3) * ‖((t, x) : ℝ × ℝ) - (t₀, x₀)‖ + (c / 3) * ‖((t, x) : ℝ × ℝ) - (t₀, x₀)‖ := by
          gcongr
        _ ≤ c * ‖((t, x) : ℝ × ℝ) - (t₀, x₀)‖ := by nlinarith [norm_nonneg (((t, x) : ℝ × ℝ) - (t₀, x₀))]
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨fun p => (hF_has p).differentiableAt, by simp, ?_⟩
    have heq_fd : fderiv ℝ (fun q : ℝ × ℝ => ∫ s in (0 : ℝ)..q.1, g (s, q.2)) =
        fun p => (g p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (∫ s in (0 : ℝ)..p.1, gx (s, p.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ :=
      funext fun p => (hF_has p).fderiv
    rw [heq_fd]
    exact ((hg.of_le (by exact_mod_cast Nat.le_succ k)).smul contDiff_const).add
      ((ih gx hgx_cd).smul contDiff_const)

/-- Global existence & uniqueness of the 1D ODE `y'(t) = f(t, y(t)), y(0) = x₀` for any
continuous `f : ℝ × ℝ → ℝ` that is globally bounded (`‖f(t, x)‖ ≤ M`) and globally
`K`-Lipschitz in its second argument. -/
theorem existsUnique_global_ode_1d {f : ℝ × ℝ → ℝ} {M K : NNReal}
    (hf_cont : Continuous f)
    (hf_bdd : ∀ t x : ℝ, ‖f (t, x)‖ ≤ M)
    (hf_lip : ∀ t : ℝ, LipschitzWith K (fun x => f (t, x)))
    (x₀ : ℝ) :
    ∃! y : ℝ → ℝ, y 0 = x₀ ∧ ∀ t : ℝ, HasDerivAt y (f (t, y t)) t := by
  -- Uniqueness on `ℝ` via Grönwall (`dist_le_of_trajectories_ODE`):
  have hunique : ∀ y₁ y₂ : ℝ → ℝ,
      y₁ 0 = y₂ 0 →
      (∀ t : ℝ, HasDerivAt y₁ (f (t, y₁ t)) t) →
      (∀ t : ℝ, HasDerivAt y₂ (f (t, y₂ t)) t) →
      ∀ t : ℝ, y₁ t = y₂ t := by
    intro y₁ y₂ h0 h₁ h₂ t
    rcases le_total 0 t with ht | ht
    · have hd := dist_le_of_trajectories_ODE (v := fun s x => f (s, x)) (K := K) (δ := 0) (a := 0) (b := t)
        hf_lip
        (fun s _ => (h₁ s).continuousAt.continuousWithinAt)
        (fun s _ => (h₁ s).hasDerivWithinAt)
        (fun s _ => (h₂ s).continuousAt.continuousWithinAt)
        (fun s _ => (h₂ s).hasDerivWithinAt)
        (by rw [h0, dist_self])
        t ⟨ht, le_rfl⟩
      rw [zero_mul] at hd
      exact dist_le_zero.mp hd
    · have hlip_neg : ∀ s : ℝ, LipschitzWith K (fun x => -f (-s, x)) := fun s x₁ x₂ => by
        simpa [edist_neg_neg] using hf_lip (-s) x₁ x₂
      have hd := dist_le_of_trajectories_ODE (v := fun s x => -f (-s, x)) (K := K) (δ := 0) (a := 0) (b := -t)
        hlip_neg
        (fun s _ => ((h₁ (-s)).continuousAt.comp continuousAt_neg).continuousWithinAt)
        (fun s _ => by
          have hc := HasDerivAt.comp s (h₁ (-s)) (hasDerivAt_neg s)
          simpa [Function.comp_def] using hc.hasDerivWithinAt)
        (fun s _ => ((h₂ (-s)).continuousAt.comp continuousAt_neg).continuousWithinAt)
        (fun s _ => by
          have hc := HasDerivAt.comp s (h₂ (-s)) (hasDerivAt_neg s)
          simpa [Function.comp_def] using hc.hasDerivWithinAt)
        (by simp [h0])
        (-t) ⟨neg_nonneg.mpr ht, le_rfl⟩
      simp only [zero_mul, Function.comp_apply, neg_neg] at hd
      exact dist_le_zero.mp hd
  -- Local existence on `Icc (-R) R` via Mathlib's `ODE.FunSpace.exists_isFixedPt_next`:
  have hex_R : ∀ R : ℝ, 0 < R → ∃ y : ℝ → ℝ,
      y 0 = x₀ ∧ ∀ t ∈ Ioo (-R) R, HasDerivAt y (f (t, y t)) t := by
    intro R hR
    let a : NNReal := M * ⟨R, le_of_lt hR⟩ + 1
    have hPL : IsPicardLindelof (fun t x => f (t, x))
        (tmin := -R) (tmax := R) ⟨0, ⟨neg_nonpos.mpr (le_of_lt hR), le_of_lt hR⟩⟩ x₀ a 0 M K :=
      { lipschitzOnWith := fun t _ => (hf_lip t).lipschitzOnWith
        continuousOn := fun x _ => (hf_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
        norm_le := fun t _ x _ => hf_bdd t x
        mul_max_le := by
          have hmax : max (R - 0) (0 - (-R)) = R := by simp
          rw [hmax]
          change (M : ℝ) * R ≤ (M : ℝ) * R + 1 - 0
          linarith }
    obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hPL (Metric.mem_closedBall_self le_rfl)
    let γ : ℝ → ℝ := (ODE.FunSpace.next hPL (Metric.mem_closedBall_self le_rfl) α).compProj
    have hγ0 : γ 0 = x₀ := by
      simp [γ, projIcc_of_mem _ (show (0 : ℝ) ∈ Icc (-R) R from ⟨by linarith, by linarith⟩)]
    have hγ_eq : ∀ t ∈ Icc (-R) R, γ t = ODE.picard (fun t x => f (t, x)) 0 x₀ γ t := fun t ht => by
      dsimp only [γ]
      rw [ODE.FunSpace.compProj_apply, ODE.FunSpace.next_apply, hα, projIcc_of_mem _ ht]
    have hγ_cont : Continuous γ :=
      (ODE.FunSpace.next hPL (Metric.mem_closedBall_self le_rfl) α).continuous_compProj
    refine ⟨γ, hγ0, fun t ht => ?_⟩
    have hcont_fγ : Continuous (fun s => f (s, γ s)) := hf_cont.comp (continuous_id.prodMk hγ_cont)
    have hderiv_pic : HasDerivAt (fun u => x₀ + ∫ s in (0 : ℝ)..u, f (s, γ s)) (f (t, γ t)) t := by
      have h1 := intervalIntegral.integral_hasDerivAt_right
        (hcont_fγ.intervalIntegrable (μ := MeasureTheory.volume) 0 t)
        (hcont_fγ.stronglyMeasurableAtFilter _ _) hcont_fγ.continuousAt
      simpa using h1.const_add x₀
    refine hderiv_pic.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact hγ_eq s ⟨le_of_lt hs.1, le_of_lt hs.2⟩
  -- Patch over `R = (n + 1 : ℝ)` using uniqueness on overlaps!
  choose yR hyR0 hyR_d using fun n : ℕ => hex_R (n + 1 : ℝ) (by positivity)
  have hcompat : ∀ (m n : ℕ) (t : ℝ), |t| < (min m n : ℝ) + 1 → yR m t = yR n t := by
    intro m n t ht
    set R := (min m n : ℝ) + 1
    have hR_m : R ≤ (m : ℝ) + 1 := by
      dsimp only [R]
      have : (min m n : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.min_le_left m n
      linarith
    have hR_n : R ≤ (n : ℝ) + 1 := by
      dsimp only [R]
      have : (min m n : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.min_le_right m n
      linarith
    rcases le_total 0 t with ht0 | ht0
    · have hd := dist_le_of_trajectories_ODE (v := fun s x => f (s, x)) (K := K) (δ := 0) (a := 0) (b := t)
        hf_lip
        (fun s hs => (hyR_d m s ⟨by linarith [hs.1, hR_m, abs_lt.mp ht], by linarith [hs.2, hR_m, abs_lt.mp ht]⟩).continuousAt.continuousWithinAt)
        (fun s hs => (hyR_d m s ⟨by linarith [hs.1, hR_m, abs_lt.mp ht], by linarith [hs.2, hR_m, abs_lt.mp ht]⟩).hasDerivWithinAt)
        (fun s hs => (hyR_d n s ⟨by linarith [hs.1, hR_n, abs_lt.mp ht], by linarith [hs.2, hR_n, abs_lt.mp ht]⟩).continuousAt.continuousWithinAt)
        (fun s hs => (hyR_d n s ⟨by linarith [hs.1, hR_n, abs_lt.mp ht], by linarith [hs.2, hR_n, abs_lt.mp ht]⟩).hasDerivWithinAt)
        (by rw [hyR0 m, hyR0 n, dist_self])
        t ⟨ht0, le_rfl⟩
      rw [zero_mul] at hd; exact dist_le_zero.mp hd
    · have hlip_neg : ∀ s : ℝ, LipschitzWith K (fun x => -f (-s, x)) := fun s x₁ x₂ => by
        simpa [edist_neg_neg] using hf_lip (-s) x₁ x₂
      have hd := dist_le_of_trajectories_ODE (v := fun s x => -f (-s, x)) (K := K) (δ := 0) (a := 0) (b := -t)
        hlip_neg
        (fun s hs => ((hyR_d m (-s) ⟨by linarith [hs.1, hs.2, hR_m, abs_lt.mp ht], by linarith [hs.1, hs.2, hR_m, abs_lt.mp ht]⟩).continuousAt.comp continuousAt_neg).continuousWithinAt)
        (fun s hs => by
          have hc := HasDerivAt.comp s (hyR_d m (-s) ⟨by linarith [hs.1, hs.2, hR_m, abs_lt.mp ht], by linarith [hs.1, hs.2, hR_m, abs_lt.mp ht]⟩) (hasDerivAt_neg s)
          simpa [Function.comp_def] using hc.hasDerivWithinAt)
        (fun s hs => ((hyR_d n (-s) ⟨by linarith [hs.1, hs.2, hR_n, abs_lt.mp ht], by linarith [hs.1, hs.2, hR_n, abs_lt.mp ht]⟩).continuousAt.comp continuousAt_neg).continuousWithinAt)
        (fun s hs => by
          have hc := HasDerivAt.comp s (hyR_d n (-s) ⟨by linarith [hs.1, hs.2, hR_n, abs_lt.mp ht], by linarith [hs.1, hs.2, hR_n, abs_lt.mp ht]⟩) (hasDerivAt_neg s)
          simpa [Function.comp_def] using hc.hasDerivWithinAt)
        (by simp [hyR0 m, hyR0 n])
        (-t) ⟨neg_nonneg.mpr ht0, le_rfl⟩
      simp only [zero_mul, Function.comp_apply, neg_neg] at hd; exact dist_le_zero.mp hd
  let y : ℝ → ℝ := fun t => yR (Nat.ceil |t|) t
  refine ⟨y, ⟨?_, fun t => ?_⟩, fun y' ⟨hy'0, hy'_d⟩ => funext fun t => hunique y' y (hy'0.trans ?_) hy'_d ?_ t⟩
  · dsimp only [y]; rw [abs_zero, Nat.ceil_zero, hyR0 0]
  · set N := Nat.ceil |t| + 1
    have ht_lt : |t| < (N : ℝ) := by
      have : |t| ≤ (Nat.ceil |t| : ℝ) := Nat.le_ceil _
      push_cast [N]; linarith
    have hev : y =ᶠ[𝓝 t] yR N := by
      have hmem : {s : ℝ | |s| < (N : ℝ)} ∈ 𝓝 t :=
        (continuous_abs.isOpen_preimage _ isOpen_Iio).mem_nhds ht_lt
      filter_upwards [hmem] with s hs
      dsimp only [y]
      have hs_lt : |s| < (min (Nat.ceil |s|) N : ℝ) + 1 := by
        have h1 : |s| ≤ (Nat.ceil |s| : ℝ) := Nat.le_ceil _
        have h2 : |s| < (N : ℝ) := hs
        have hmin : (min (Nat.ceil |s|) N : ℝ) = min (Nat.ceil |s| : ℝ) (N : ℝ) := by simp
        rw [hmin]
        rcases min_choice (Nat.ceil |s| : ℝ) (N : ℝ) with hm | hm <;> linarith
      exact hcompat (Nat.ceil |s|) N s hs_lt
    have hyt : y t = yR N t := hev.self_of_nhds
    rw [hyt]
    exact (hyR_d N t (abs_lt.mp (by linarith [show (N : ℝ) < (N : ℝ) + 1 by linarith]))).congr_of_eventuallyEq hev
  · dsimp only [y]; rw [abs_zero, Nat.ceil_zero, hyR0 0]
  · intro s
    set N := Nat.ceil |s| + 1
    have hs_lt : |s| < (N : ℝ) := by have : |s| ≤ (Nat.ceil |s| : ℝ) := Nat.le_ceil _; push_cast [N]; linarith
    have hev : y =ᶠ[𝓝 s] yR N := by
      have hmem : {u : ℝ | |u| < (N : ℝ)} ∈ 𝓝 s :=
        (continuous_abs.isOpen_preimage _ isOpen_Iio).mem_nhds hs_lt
      filter_upwards [hmem] with u hu
      dsimp only [y]
      have hu_lt : |u| < (min (Nat.ceil |u|) N : ℝ) + 1 := by
        have h1 : |u| ≤ (Nat.ceil |u| : ℝ) := Nat.le_ceil _
        have hmin : (min (Nat.ceil |u|) N : ℝ) = min (Nat.ceil |u| : ℝ) (N : ℝ) := by simp
        rw [hmin]; rcases min_choice (Nat.ceil |u| : ℝ) (N : ℝ) with hm | hm <;> linarith
      exact hcompat (Nat.ceil |u|) N u hu_lt
    rw [hev.self_of_nhds]
    exact (hyR_d N s (abs_lt.mp (by linarith [show (N : ℝ) < (N : ℝ) + 1 by linarith]))).congr_of_eventuallyEq hev

/-- Selected global ODE flow `odeFlow f t x₀` solving `∂_t y = f(t, y), y(0) = x₀`. -/
noncomputable def odeFlow (f : ℝ × ℝ → ℝ) (t x₀ : ℝ) : ℝ :=
  if h : ∃ y : ℝ → ℝ, y 0 = x₀ ∧ ∀ s : ℝ, HasDerivAt y (f (s, y s)) s then
    Classical.choose h t
  else x₀

lemma odeFlow_spec {f : ℝ × ℝ → ℝ} {M K : NNReal}
    (hf_cont : Continuous f) (hf_bdd : ∀ t x, ‖f (t, x)‖ ≤ M)
    (hf_lip : ∀ t, LipschitzWith K (fun x => f (t, x))) (x₀ : ℝ) :
    odeFlow f 0 x₀ = x₀ ∧
    ∀ t : ℝ, HasDerivAt (fun s => odeFlow f s x₀) (f (t, odeFlow f t x₀)) t := by
  have hex := (existsUnique_global_ode_1d hf_cont hf_bdd hf_lip x₀).exists
  have hpt : ∀ s, odeFlow f s x₀ = Classical.choose hex s := fun s => by
    simp [odeFlow, hex]
  simpa only [hpt] using Classical.choose_spec hex

lemma odeFlow_eq_of_hasDerivAt {f : ℝ × ℝ → ℝ} {M K : NNReal}
    (hf_cont : Continuous f) (hf_bdd : ∀ t x, ‖f (t, x)‖ ≤ M)
    (hf_lip : ∀ t, LipschitzWith K (fun x => f (t, x)))
    {y : ℝ → ℝ} {x₀ : ℝ} (hy0 : y 0 = x₀) (hyd : ∀ t : ℝ, HasDerivAt y (f (t, y t)) t) :
    ∀ t : ℝ, y t = odeFlow f t x₀ := by
  have hu := existsUnique_global_ode_1d hf_cont hf_bdd hf_lip x₀
  have hspec := odeFlow_spec hf_cont hf_bdd hf_lip x₀
  have h1 := hu.unique ⟨hy0, hyd⟩ (y₂ := fun s => odeFlow f s x₀) hspec
  exact fun t => congrFun h1 t

lemma odeFlow_eq_of_Icc {f : ℝ × ℝ → ℝ} {M K : NNReal}
    (hf_cont : Continuous f) (hf_bdd : ∀ t x, ‖f (t, x)‖ ≤ M)
    (hf_lip : ∀ t, LipschitzWith K (fun x => f (t, x)))
    {y : ℝ → ℝ} {x₀ : ℝ} (hy0 : y 0 = x₀)
    (hyd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y (f (t, y t)) t) :
    ∀ t ∈ Icc (0 : ℝ) 1, y t = odeFlow f t x₀ := by
  have hspec := odeFlow_spec hf_cont hf_bdd hf_lip x₀
  intro t ht
  have hd := dist_le_of_trajectories_ODE (v := fun s x => f (s, x)) (K := K) (δ := 0) (a := 0) (b := t)
    hf_lip
    (fun s hs => (hyd s ⟨hs.1, le_trans hs.2 ht.2⟩).continuousAt.continuousWithinAt)
    (fun s hs => (hyd s ⟨hs.1, le_trans (le_of_lt hs.2) ht.2⟩).hasDerivWithinAt)
    (fun s _ => (hspec.2 s).continuousAt.continuousWithinAt)
    (fun s _ => (hspec.2 s).hasDerivWithinAt)
    (by rw [hy0, hspec.1, dist_self])
    t ⟨ht.1, le_rfl⟩
  rw [zero_mul] at hd
  exact dist_le_zero.mp hd

lemma odeFlow_add_one {f : ℝ × ℝ → ℝ} {M K : NNReal}
    (hf_cont : Continuous f) (hf_bdd : ∀ t x, ‖f (t, x)‖ ≤ M)
    (hf_lip : ∀ t, LipschitzWith K (fun x => f (t, x)))
    (hf_per : ∀ t x, f (t, x + 1) = f (t, x)) (t x₀ : ℝ) :
    odeFlow f t (x₀ + 1) = odeFlow f t x₀ + 1 := by
  have hspec := odeFlow_spec hf_cont hf_bdd hf_lip x₀
  symm
  refine odeFlow_eq_of_hasDerivAt hf_cont hf_bdd hf_lip
    (y := fun s => odeFlow f s x₀ + 1) (by rw [hspec.1]) (fun s => ?_) t
  simpa [hf_per] using (hspec.2 s).add_const (1 : ℝ)

/-- Grönwall Lipschitz estimate for `odeFlow f t` in `x₀`. -/
lemma odeFlow_dist_le {f : ℝ × ℝ → ℝ} {M K : NNReal}
    (hf_cont : Continuous f) (hf_bdd : ∀ t x, ‖f (t, x)‖ ≤ M)
    (hf_lip : ∀ t, LipschitzWith K (fun x => f (t, x))) (t x₁ x₂ : ℝ) :
    |odeFlow f t x₁ - odeFlow f t x₂| ≤ |x₁ - x₂| * Real.exp ((K : ℝ) * |t|) := by
  have h1 := odeFlow_spec hf_cont hf_bdd hf_lip x₁
  have h2 := odeFlow_spec hf_cont hf_bdd hf_lip x₂
  rcases le_total 0 t with ht | ht
  · have hd := dist_le_of_trajectories_ODE (v := fun s x => f (s, x)) (K := K)
      (δ := |x₁ - x₂|) (a := 0) (b := t) hf_lip
      (fun s _ => (h1.2 s).continuousAt.continuousWithinAt)
      (fun s _ => (h1.2 s).hasDerivWithinAt)
      (fun s _ => (h2.2 s).continuousAt.continuousWithinAt)
      (fun s _ => (h2.2 s).hasDerivWithinAt)
      (by rw [h1.1, h2.1, Real.dist_eq])
      t ⟨ht, le_rfl⟩
    simpa [Real.dist_eq, abs_of_nonneg ht] using hd
  · have hlip_neg : ∀ s : ℝ, LipschitzWith K (fun x => -f (-s, x)) := fun s a b => by
      simpa [edist_neg_neg] using hf_lip (-s) a b
    have hd := dist_le_of_trajectories_ODE (v := fun s x => -f (-s, x)) (K := K)
      (δ := |x₁ - x₂|) (a := 0) (b := -t) hlip_neg
      (fun s _ => ((h1.2 (-s)).continuousAt.comp continuousAt_neg).continuousWithinAt)
      (fun s _ => by simpa [Function.comp_def] using (HasDerivAt.comp s (h1.2 (-s)) (hasDerivAt_neg s)).hasDerivWithinAt)
      (fun s _ => ((h2.2 (-s)).continuousAt.comp continuousAt_neg).continuousWithinAt)
      (fun s _ => by simpa [Function.comp_def] using (HasDerivAt.comp s (h2.2 (-s)) (hasDerivAt_neg s)).hasDerivWithinAt)
      (by simp [h1.1, h2.1, Real.dist_eq])
      (-t) ⟨neg_nonneg.mpr ht, le_rfl⟩
    simpa [Real.dist_eq, neg_neg, abs_of_nonpos ht] using hd

/-- Exact variational derivative formula for a smooth 1D ODE flow:
`∂_x (odeFlow f t x₀) = exp (∫ s in 0..t, ∂_x f (s, odeFlow f s x₀))`. -/
theorem odeFlow_hasDerivAt_x {f : ℝ × ℝ → ℝ} {M K : NNReal}
    (hf_cd : ContDiff ℝ 1 f) (hf_bdd : ∀ t x, ‖f (t, x)‖ ≤ M)
    (hf_lip : ∀ t, LipschitzWith K (fun x => f (t, x))) (t x₀ : ℝ) :
    HasDerivAt (fun x => odeFlow f t x)
      (Real.exp (∫ s in (0 : ℝ)..t, deriv (fun y => f (s, y)) (odeFlow f s x₀))) x₀ := by
  let fx : ℝ × ℝ → ℝ := fun p => deriv (fun y => f (p.1, y)) p.2
  have hfx_cont : Continuous fx := by
    have hfd : Continuous (fderiv ℝ f) := (contDiff_one_iff_fderiv.mp hf_cd).2
    have heq : fx = fun p => fderiv ℝ f p (0, 1) := by
      funext ⟨s, y⟩
      have h1 : HasFDerivAt f (fderiv ℝ f (s, y)) (s, y) :=
        (hf_cd.differentiable (by simp)).differentiableAt.hasFDerivAt
      have h2 : HasDerivAt (fun u : ℝ => (s, u)) ((0 : ℝ), (1 : ℝ)) y :=
        (hasDerivAt_const y s).prodMk (hasDerivAt_id y)
      exact (h1.comp_hasDerivAt y h2).deriv
    rw [heq]; exact hfd.clm_apply continuous_const
  have hfx_deriv : ∀ s y : ℝ, HasDerivAt (fun z => f (s, z)) (fx (s, y)) y := fun s y => by
    have h1 : HasFDerivAt f (fderiv ℝ f (s, y)) (s, y) :=
      (hf_cd.differentiable (by simp)).differentiableAt.hasFDerivAt
    have h2 : HasDerivAt (fun u : ℝ => (s, u)) ((0 : ℝ), (1 : ℝ)) y :=
      (hasDerivAt_const y s).prodMk (hasDerivAt_id y)
    have h3 : HasDerivAt (fun z => f (s, z)) (fderiv ℝ f (s, y) (0, 1)) y :=
      h1.comp_hasDerivAt y h2
    simpa only [fx, h3.deriv] using h3
  have hf_cont : Continuous f := hf_cd.continuous
  -- For any `h ≠ 0`, `Δ(s) = (odeFlow f s (x₀ + h) - odeFlow f s x₀) / h` satisfies
  -- `Δ(s) = exp (∫ u in 0..s, A_h u)` where `A_h u = ∫ v in 0..1, fx (u, odeFlow f u x₀ + v * (odeFlow f u (x₀ + h) - odeFlow f u x₀))`!
  have hdiff_quot : ∀ h : ℝ, h ≠ 0 →
      (odeFlow f t (x₀ + h) - odeFlow f t x₀) / h =
      Real.exp (∫ s in (0 : ℝ)..t,
        ∫ v in (0 : ℝ)..1,
          fx (s, odeFlow f s x₀ + v * (odeFlow f s (x₀ + h) - odeFlow f s x₀))) := by
    intro h hh
    let y₁ : ℝ → ℝ := fun s => odeFlow f s (x₀ + h)
    let y₀ : ℝ → ℝ := fun s => odeFlow f s x₀
    have hy₁ := odeFlow_spec hf_cont hf_bdd hf_lip (x₀ + h)
    have hy₀ := odeFlow_spec hf_cont hf_bdd hf_lip x₀
    let A : ℝ → ℝ := fun s =>
      ∫ v in (0 : ℝ)..1, fx (s, y₀ s + v * (y₁ s - y₀ s))
    have hA_cont : Continuous A := by
      have hcomp : Continuous (fun p : ℝ × ℝ => fx (p.1, y₀ p.1 + p.2 * (y₁ p.1 - y₀ p.1))) :=
        hfx_cont.comp (continuous_fst.prodMk
          (((fun s => (hy₀.2 s).continuousAt) |> continuous_iff_continuousAt.mpr |>.comp continuous_fst).add
            (continuous_snd.mul
              (((fun s => (hy₁.2 s).continuousAt) |> continuous_iff_continuousAt.mpr |>.comp continuous_fst).sub
                ((fun s => (hy₀.2 s).continuousAt) |> continuous_iff_continuousAt.mpr |>.comp continuous_fst)))))
      -- `s ↦ ∫ v in 0..1, F (s, v)` is continuous when `F` is continuous on `ℝ × ℝ`:
      have hcont_int := contDiff_intervalIntegral_param 0 (fun p : ℝ × ℝ => fx (p.2, y₀ p.2 + p.1 * (y₁ p.2 - y₀ p.2)))
        (contDiff_zero.mpr (hcomp.comp (continuous_snd.prodMk continuous_fst)))
      exact (contDiff_zero.mp hcont_int).comp (continuous_const.prodMk continuous_id)
    have hFTC_y : ∀ s : ℝ, f (s, y₁ s) - f (s, y₀ s) = A s * (y₁ s - y₀ s) := by
      intro s
      have hd_v : ∀ v : ℝ,
          HasDerivAt (fun u => f (s, y₀ s + u * (y₁ s - y₀ s)))
            (fx (s, y₀ s + v * (y₁ s - y₀ s)) * (y₁ s - y₀ s)) v := fun v => by
        have h1 := hfx_deriv s (y₀ s + v * (y₁ s - y₀ s))
        have h2 : HasDerivAt (fun u : ℝ => y₀ s + u * (y₁ s - y₀ s)) (y₁ s - y₀ s) v := by
          simpa only [one_mul] using ((hasDerivAt_id' v).mul_const (y₁ s - y₀ s)).const_add (y₀ s)
        exact h1.comp v h2
      have hcont_v : Continuous (fun v => fx (s, y₀ s + v * (y₁ s - y₀ s)) * (y₁ s - y₀ s)) :=
        (hfx_cont.comp (continuous_const.prodMk (continuous_const.add (continuous_id.mul continuous_const)))).mul
          continuous_const
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd_v v)
        (hcont_v.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
      rw [intervalIntegral.integral_mul_const] at hint
      simpa [A] using hint.symm
    let ψ : ℝ → ℝ := fun s => ((y₁ s - y₀ s) / h) * Real.exp (-(∫ u in (0 : ℝ)..s, A u))
    have hψ_d : ∀ s : ℝ, HasDerivAt ψ 0 s := fun s => by
      have hd1 : HasDerivAt (fun u => (y₁ u - y₀ u) / h) (A s * ((y₁ s - y₀ s) / h)) s := by
        have h := ((hy₁.2 s).sub (hy₀.2 s)).div_const h
        rw [hFTC_y s, mul_div_assoc] at h
        exact h
      have hd_int : HasDerivAt (fun u => ∫ r in (0 : ℝ)..u, A r) (A s) s :=
        intervalIntegral.integral_hasDerivAt_right
          (hA_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 s)
          (hA_cont.stronglyMeasurableAtFilter _ _) hA_cont.continuousAt
      have hd2 : HasDerivAt (fun u => Real.exp (-(∫ r in (0 : ℝ)..u, A r)))
          (Real.exp (-(∫ r in (0 : ℝ)..s, A r)) * (-A s)) s :=
        (hd_int.neg).exp
      have hprod := hd1.mul hd2
      convert hprod using 1; ring
    have hψ_eq : ψ t = ψ 0 := is_const_of_deriv_eq_zero (fun s => (hψ_d s).differentiableAt)
      (fun s => (hψ_d s).deriv) t 0
    have hψ0 : ψ 0 = 1 := by
      dsimp only [ψ, y₁, y₀]; rw [hy₁.1, hy₀.1, add_sub_cancel_left, div_self hh]
      simp
    rw [hψ0] at hψ_eq
    dsimp only [ψ] at hψ_eq
    have hexp_mul := congrArg (fun z => z * Real.exp (∫ u in (0 : ℝ)..t, A u)) hψ_eq
    simp only [one_mul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hexp_mul
    exact hexp_mul
  -- Pass `h → 0` using `hasDerivAt_iff_tendsto_slope_zero`:
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hlim : Tendsto (fun h : ℝ => Real.exp (∫ s in (0 : ℝ)..t,
      ∫ v in (0 : ℝ)..1,
        fx (s, odeFlow f s x₀ + v * (odeFlow f s (x₀ + h) - odeFlow f s x₀))))
      (𝓝[≠] (0 : ℝ))
      (𝓝 (Real.exp (∫ s in (0 : ℝ)..t, fx (s, odeFlow f s x₀)))) := by
    refine Real.continuous_exp.continuousAt.tendsto.comp ?_
    rw [Metric.tendsto_nhds]
    intro ε hε
    let y₀ : ℝ → ℝ := fun s => odeFlow f s x₀
    have hy₀ := odeFlow_spec hf_cont hf_bdd hf_lip x₀
    have hy₀_cont : Continuous y₀ := continuous_iff_continuousAt.mpr fun s => (hy₀.2 s).continuousAt
    let B := sSup ((fun s => |y₀ s|) '' uIcc 0 t)
    have hB_bdd : BddAbove ((fun s => |y₀ s|) '' uIcc 0 t) :=
      (isCompact_uIcc.image (hy₀_cont.abs)).bddAbove
    let Krect : Set (ℝ × ℝ) := uIcc 0 t ×ˢ Icc (-B - 1) (B + 1)
    have hK_comp : IsCompact Krect := isCompact_uIcc.prod isCompact_Icc
    have huc := hK_comp.uniformContinuousOn_of_continuous hfx_cont.continuousOn
    obtain ⟨δ₁, hδ₁, hδ₁_prop⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (|t| + 1)) (by positivity)
    set E := Real.exp ((K : ℝ) * |t|)
    have hE_pos : 0 < E := Real.exp_pos _
    set δ := min (1 / (2 * E)) (δ₁ / (2 * E))
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    have hmem : Metric.ball (0 : ℝ) δ ∈ 𝓝[≠] (0 : ℝ) :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ_pos)
    filter_upwards [hmem] with h hh
    have hh_abs : |h| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hh
    have hdiff_s : ∀ s ∈ uIcc 0 t, |odeFlow f s (x₀ + h) - y₀ s| < min 1 δ₁ := by
      intro s hs
      have h1 := odeFlow_dist_le hf_cont hf_bdd hf_lip s (x₀ + h) x₀
      rw [add_sub_cancel_left] at h1
      have hs_le : |s| ≤ |t| := by
        rcases le_total 0 t with ht | ht
        · rw [uIcc_of_le ht] at hs; rw [abs_of_nonneg hs.1, abs_of_nonneg ht]; exact hs.2
        · rw [uIcc_of_ge ht] at hs; rw [abs_of_nonpos hs.2, abs_of_nonpos ht]; linarith [hs.1]
      have hexp_le : Real.exp ((K : ℝ) * |s|) ≤ E :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs_le K.coe_nonneg)
      have h2 : |h| * Real.exp ((K : ℝ) * |s|) ≤ |h| * E :=
        mul_le_mul_of_nonneg_left hexp_le (abs_nonneg h)
      have h3 : |h| * E < min (1 / 2) (δ₁ / 2) := by
        rw [lt_min_iff]
        constructor
        · have hlt := lt_of_lt_of_le hh_abs (min_le_left _ _)
          have := mul_lt_mul_of_pos_right hlt hE_pos
          have heq : 1 / (2 * E) * E = 1 / 2 := by field_simp [ne_of_gt hE_pos]
          linarith
        · have hlt := lt_of_lt_of_le hh_abs (min_le_right _ _)
          have := mul_lt_mul_of_pos_right hlt hE_pos
          have heq : δ₁ / (2 * E) * E = δ₁ / 2 := by field_simp [ne_of_gt hE_pos]
          linarith
      rw [lt_min_iff] at h3 ⊢
      exact ⟨by linarith, by linarith⟩
    have hcont_inner : Continuous (fun s => ∫ v in (0 : ℝ)..1,
        fx (s, y₀ s + v * (odeFlow f s (x₀ + h) - y₀ s))) := by
      have hy₁_cont : Continuous (fun s => odeFlow f s (x₀ + h)) :=
        continuous_iff_continuousAt.mpr fun s => (odeFlow_spec hf_cont hf_bdd hf_lip (x₀ + h)).2 s |>.continuousAt
      have hc : Continuous (fun p : ℝ × ℝ => fx (p.2, y₀ p.2 + p.1 * (odeFlow f p.2 (x₀ + h) - y₀ p.2))) :=
        hfx_cont.comp (continuous_snd.prodMk
          ((hy₀_cont.comp continuous_snd).add (continuous_fst.mul
            ((hy₁_cont.comp continuous_snd).sub (hy₀_cont.comp continuous_snd)))))
      exact (contDiff_zero.mp (contDiff_intervalIntegral_param 0 _ (contDiff_zero.mpr hc))).comp
        (continuous_const.prodMk continuous_id)
    have hcont_lim : Continuous (fun s => fx (s, y₀ s)) :=
      hfx_cont.comp (continuous_id.prodMk hy₀_cont)
    rw [Real.dist_eq, ← intervalIntegral.integral_sub
      (hcont_inner.intervalIntegrable (μ := MeasureTheory.volume) 0 t)
      (hcont_lim.intervalIntegrable (μ := MeasureTheory.volume) 0 t)]
    have hbound : ‖∫ s in (0 : ℝ)..t,
        ((∫ v in (0 : ℝ)..1, fx (s, y₀ s + v * (odeFlow f s (x₀ + h) - y₀ s))) - fx (s, y₀ s))‖ ≤
        (ε / (|t| + 1)) * |t - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
      have hsIcc : s ∈ uIcc 0 t := Ioc_subset_Icc_self hs
      have hconst : fx (s, y₀ s) = ∫ _v in (0 : ℝ)..1, fx (s, y₀ s) := by simp
      have hcont_v : Continuous (fun v : ℝ => fx (s, y₀ s + v * (odeFlow f s (x₀ + h) - y₀ s))) :=
        hfx_cont.comp (continuous_const.prodMk (continuous_const.add (continuous_id.mul continuous_const)))
      rw [hconst, ← intervalIntegral.integral_sub
        (hcont_v.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
        intervalIntegrable_const]
      have hbin : ‖∫ v in (0 : ℝ)..1, (fx (s, y₀ s + v * (odeFlow f s (x₀ + h) - y₀ s)) - fx (s, y₀ s))‖ ≤
          (ε / (|t| + 1)) * |1 - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => ?_
        rw [uIoc_of_le zero_le_one] at hv
        have hy0_B : |y₀ s| ≤ B := le_csSup hB_bdd ⟨s, hsIcc, rfl⟩
        have hds := hdiff_s s hsIcc
        have hds1 : |odeFlow f s (x₀ + h) - y₀ s| < 1 := lt_of_lt_of_le hds (min_le_left _ _)
        have hds2 : |odeFlow f s (x₀ + h) - y₀ s| < δ₁ := lt_of_lt_of_le hds (min_le_right _ _)
        have hshift : |v * (odeFlow f s (x₀ + h) - y₀ s)| < min 1 δ₁ := by
          rw [abs_mul, abs_of_pos hv.1]
          exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hv.2) hds
        have hp1 : (s, y₀ s + v * (odeFlow f s (x₀ + h) - y₀ s)) ∈ Krect := by
          refine ⟨hsIcc, ?_⟩
          have h1 := lt_of_lt_of_le hshift (min_le_left _ _)
          rw [abs_le] at hy0_B; rw [abs_lt] at h1
          constructor <;> linarith
        have hp0 : (s, y₀ s) ∈ Krect := by
          refine ⟨hsIcc, ?_⟩
          rw [abs_le] at hy0_B; constructor <;> linarith
        have hdist : dist (s, y₀ s + v * (odeFlow f s (x₀ + h) - y₀ s)) (s, y₀ s) < δ₁ := by
          change max (dist s s) (dist _ _) < δ₁
          rw [dist_self, max_eq_right dist_nonneg, Real.dist_eq, add_sub_cancel_left]
          exact lt_of_lt_of_le hshift (min_le_right _ _)
        exact le_of_lt (by simpa [Real.dist_eq] using hδ₁_prop _ hp1 _ hp0 hdist)
      simpa using hbin
    rw [Real.norm_eq_abs, sub_zero] at hbound
    have hlt : ε / (|t| + 1) * |t| < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg t]
    exact lt_of_le_of_lt hbound hlt
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have h1 := hdiff_quot h hh
  simpa [smul_eq_mul, div_eq_inv_mul] using h1.symm

/-- `C^∞` smoothness of `(t, x) ↦ odeFlow f t x` on `ℝ × ℝ` when `f : ℝ × ℝ → ℝ` is `C^∞`,
globally bounded, and globally `K`-Lipschitz in `x`. -/
theorem odeFlow_contDiff_infty {f : ℝ × ℝ → ℝ} {M K : NNReal}
    (hf_cd : ContDiff ℝ ∞ f) (hf_bdd : ∀ t x, ‖f (t, x)‖ ≤ M)
    (hf_lip : ∀ t, LipschitzWith K (fun x => f (t, x))) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => odeFlow f p.1 p.2) := by
  have hf_cont : Continuous f := hf_cd.continuous
  have hf_c1 : ContDiff ℝ 1 f := hf_cd.of_le (by simp)
  let fx : ℝ × ℝ → ℝ := fun p => deriv (fun y => f (p.1, y)) p.2
  have hfx_cd : ContDiff ℝ ∞ fx := by
    have heq : fx = fun p => fderiv ℝ f p (0, 1) := by
      funext ⟨s, y⟩
      have h1 : HasFDerivAt f (fderiv ℝ f (s, y)) (s, y) :=
        (hf_c1.differentiable (by simp)).differentiableAt.hasFDerivAt
      have h2 : HasDerivAt (fun u : ℝ => (s, u)) ((0 : ℝ), (1 : ℝ)) y :=
        (hasDerivAt_const y s).prodMk (hasDerivAt_id y)
      exact (h1.comp_hasDerivAt y h2).deriv
    rw [heq]
    exact (hf_cd.fderiv_right (by simp)).clm_apply contDiff_const
  -- Continuity of `(t, x) ↦ odeFlow f t x`:
  have hcont_flow : Continuous (fun p : ℝ × ℝ => odeFlow f p.1 p.2) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨t₀, x₀⟩
    rw [Metric.continuousAt_iff]
    intro ε hε
    set E := Real.exp ((K : ℝ) * (|t₀| + 1))
    set δ := min 1 (min (ε / (2 * ((M : ℝ) + 1))) (ε / (2 * E)))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
    refine ⟨δ, hδ_pos, fun ⟨t, x⟩ htx => ?_⟩
    have ht_lt : |t - t₀| < δ := by
      have : dist t t₀ ≤ dist (t, x) (t₀, x₀) := le_max_left _ _
      simpa [Real.dist_eq] using lt_of_le_of_lt this htx
    have hx_lt : |x - x₀| < δ := by
      have : dist x x₀ ≤ dist (t, x) (t₀, x₀) := le_max_right _ _
      simpa [Real.dist_eq] using lt_of_le_of_lt this htx
    -- `|Φ(t, x) - Φ(t₀, x₀)| ≤ |Φ(t, x) - Φ(t, x₀)| + |Φ(t, x₀) - Φ(t₀, x₀)|`:
    have h1 := odeFlow_dist_le hf_cont hf_bdd hf_lip t x x₀
    have ht_bound : |t| ≤ |t₀| + 1 := by
      have hlt1 : |t - t₀| < 1 := lt_of_lt_of_le ht_lt (min_le_left _ _)
      have := abs_sub_abs_le_abs_sub t t₀
      linarith
    have h1' : |odeFlow f t x - odeFlow f t x₀| < ε / 2 := by
      have hE : Real.exp ((K : ℝ) * |t|) ≤ E :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht_bound K.coe_nonneg)
      have hxE : |x - x₀| * E < ε / 2 := by
        have hlt := lt_of_lt_of_le hx_lt (le_trans (min_le_right _ _) (min_le_right _ _))
        have hE_pos : 0 < E := Real.exp_pos _
        have := mul_lt_mul_of_pos_right hlt hE_pos
        have heq : ε / (2 * E) * E = ε / 2 := by field_simp [ne_of_gt hE_pos]
        linarith
      calc |odeFlow f t x - odeFlow f t x₀| ≤ |x - x₀| * Real.exp ((K : ℝ) * |t|) := h1
        _ ≤ |x - x₀| * E := mul_le_mul_of_nonneg_left hE (abs_nonneg _)
        _ < ε / 2 := hxE
    have h2 : |odeFlow f t x₀ - odeFlow f t₀ x₀| < ε / 2 := by
      have hspec := odeFlow_spec hf_cont hf_bdd hf_lip x₀
      have hmvt : ‖odeFlow f t x₀ - odeFlow f t₀ x₀‖ ≤ (M : ℝ) * ‖t - t₀‖ := by
        rcases le_total t₀ t with hle | hle
        · exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (fun s _ => (hspec.2 s).hasDerivWithinAt)
            (fun s _ => hf_bdd s (odeFlow f s x₀)) (convex_Icc t₀ t)
            (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle)
        · have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (fun s _ => (hspec.2 s).hasDerivWithinAt)
            (fun s _ => hf_bdd s (odeFlow f s x₀)) (convex_Icc t t₀)
            (right_mem_Icc.mpr hle) (left_mem_Icc.mpr hle)
          simpa [norm_sub_rev] using h
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
      have hlt := lt_of_lt_of_le ht_lt (le_trans (min_le_right _ _) (min_le_left _ _))
      have hM1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
      have := mul_lt_mul_of_pos_left hlt hM1
      have heq : ((M : ℝ) + 1) * (ε / (2 * ((M : ℝ) + 1))) = ε / 2 := by field_simp [ne_of_gt hM1]
      nlinarith [abs_nonneg (t - t₀)]
    rw [Real.dist_eq]
    calc |odeFlow f t x - odeFlow f t₀ x₀|
        = |(odeFlow f t x - odeFlow f t x₀) + (odeFlow f t x₀ - odeFlow f t₀ x₀)| := by ring_nf
      _ ≤ |odeFlow f t x - odeFlow f t x₀| + |odeFlow f t x₀ - odeFlow f t₀ x₀| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1' h2
      _ = ε := add_halves ε
  -- Joint Fréchet derivative of `(t, x) ↦ odeFlow f t x`:
  have hhas_fd : ∀ p : ℝ × ℝ,
      HasFDerivAt (fun q : ℝ × ℝ => odeFlow f q.1 q.2)
        ((f (p.1, odeFlow f p.1 p.2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
         (Real.exp (∫ s in (0 : ℝ)..p.1, fx (s, odeFlow f s p.2))) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    rintro ⟨t₀, x₀⟩
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    -- Split `Φ(t, x) - Φ(t₀, x₀) = (Φ(t, x) - Φ(t₀, x)) + (Φ(t₀, x) - Φ(t₀, x₀))`:
    have hd_x := odeFlow_hasDerivAt_x hf_c1 hf_bdd hf_lip t₀ x₀
    have hlo_x := (Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hd_x)) (half_pos hc)
    obtain ⟨δ₁, hδ₁, hδ₁_x⟩ := Metric.eventually_nhds_iff.mp hlo_x
    have hcont_fΦ : Continuous (fun q : ℝ × ℝ => f (q.1, odeFlow f q.1 q.2)) :=
      hf_cont.comp (continuous_fst.prodMk hcont_flow)
    obtain ⟨δ₂, hδ₂, hδ₂_f⟩ := Metric.continuousAt_iff.mp (hcont_fΦ.continuousAt (x := (t₀, x₀))) (c / 2) (half_pos hc)
    set δ := min δ₁ δ₂
    have hδ_pos : 0 < δ := lt_min hδ₁ hδ₂
    filter_upwards [Metric.ball_mem_nhds (t₀, x₀) hδ_pos] with ⟨t, x⟩ htx
    have ht_le_n : |t - t₀| ≤ ‖((t, x) : ℝ × ℝ) - (t₀, x₀)‖ := by
      simp [Real.norm_eq_abs]
    have hx_le_n : |x - x₀| ≤ ‖((t, x) : ℝ × ℝ) - (t₀, x₀)‖ := by
      simp [Real.norm_eq_abs]
    have hx_lt : dist x x₀ < δ := lt_of_le_of_lt (le_max_right _ _) htx
    have ht_lt : dist t t₀ < δ := lt_of_le_of_lt (le_max_left _ _) htx
    have hterm_x : ‖odeFlow f t₀ x - odeFlow f t₀ x₀ -
        Real.exp (∫ s in (0 : ℝ)..t₀, fx (s, odeFlow f s x₀)) * (x - x₀)‖ ≤ (c / 2) * |x - x₀| := by
      have h := hδ₁_x (lt_of_lt_of_le hx_lt (min_le_left _ _))
      simpa [smul_eq_mul, mul_comm, Real.norm_eq_abs] using h
    -- By MVT on `s ↦ odeFlow f s x - f (t₀, odeFlow f t₀ x₀) * s` between `t₀` and `t`:
    have hterm_t : ‖odeFlow f t x - odeFlow f t₀ x - f (t₀, odeFlow f t₀ x₀) * (t - t₀)‖ ≤ (c / 2) * |t - t₀| := by
      let φ : ℝ → ℝ := fun s => odeFlow f s x - f (t₀, odeFlow f t₀ x₀) * s
      have hφ_d : ∀ s : ℝ, HasDerivAt φ (f (s, odeFlow f s x) - f (t₀, odeFlow f t₀ x₀)) s := fun s =>
        ((odeFlow_spec hf_cont hf_bdd hf_lip x).2 s).sub
          (by simpa using (hasDerivAt_id s).const_mul (f (t₀, odeFlow f t₀ x₀)))
      have hφ_b : ∀ s ∈ uIcc t₀ t, ‖f (s, odeFlow f s x) - f (t₀, odeFlow f t₀ x₀)‖ ≤ c / 2 := by
        intro s hs
        have hs_dist : dist (s, x) (t₀, x₀) < δ₂ := by
          change max (dist s t₀) (dist x x₀) < δ₂
          rw [max_lt_iff]
          refine ⟨?_, lt_of_lt_of_le hx_lt (min_le_right _ _)⟩
          rcases le_total t₀ t with hle | hle
          · rw [uIcc_of_le hle] at hs
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
            have ht' : t - t₀ < δ₂ := by
              have := lt_of_lt_of_le ht_lt (min_le_right _ _)
              rwa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)] at this
            linarith [hs.2]
          · rw [uIcc_of_ge hle] at hs
            rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2)]
            have ht' : t₀ - t < δ₂ := by
              have := lt_of_lt_of_le ht_lt (min_le_right _ _)
              rwa [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at this
            linarith [hs.1]
        exact le_of_lt (by simpa [Real.dist_eq] using hδ₂_f hs_dist)
      have hmvt : ‖φ t - φ t₀‖ ≤ (c / 2) * ‖t - t₀‖ := by
        rcases le_total t₀ t with hle | hle
        · exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (fun s _ => (hφ_d s).hasDerivWithinAt) (fun s hs => hφ_b s (uIcc_of_le hle ▸ hs))
            (convex_Icc t₀ t) (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle)
        · have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (fun s _ => (hφ_d s).hasDerivWithinAt) (fun s hs => hφ_b s (uIcc_of_ge hle ▸ hs))
            (convex_Icc t t₀) (right_mem_Icc.mpr hle) (left_mem_Icc.mpr hle)
          simpa [norm_sub_rev] using h
      have hrew : φ t - φ t₀ = odeFlow f t x - odeFlow f t₀ x - f (t₀, odeFlow f t₀ x₀) * (t - t₀) := by
        dsimp only [φ]; ring
      rw [hrew] at hmvt
      simpa [Real.norm_eq_abs] using hmvt
    change ‖odeFlow f t x - odeFlow f t₀ x₀ -
        (f (t₀, odeFlow f t₀ x₀) * (t - t₀) + Real.exp (∫ s in (0 : ℝ)..t₀, fx (s, odeFlow f s x₀)) * (x - x₀))‖ ≤
        c * ‖((t, x) : ℝ × ℝ) - (t₀, x₀)‖
    have hsplit : odeFlow f t x - odeFlow f t₀ x₀ -
        (f (t₀, odeFlow f t₀ x₀) * (t - t₀) + Real.exp (∫ s in (0 : ℝ)..t₀, fx (s, odeFlow f s x₀)) * (x - x₀)) =
        (odeFlow f t x - odeFlow f t₀ x - f (t₀, odeFlow f t₀ x₀) * (t - t₀)) +
        (odeFlow f t₀ x - odeFlow f t₀ x₀ - Real.exp (∫ s in (0 : ℝ)..t₀, fx (s, odeFlow f s x₀)) * (x - x₀)) := by ring
    rw [hsplit]
    calc ‖_ + _‖ ≤ ‖odeFlow f t x - odeFlow f t₀ x - f (t₀, odeFlow f t₀ x₀) * (t - t₀)‖ +
          ‖odeFlow f t₀ x - odeFlow f t₀ x₀ - Real.exp (∫ s in (0 : ℝ)..t₀, fx (s, odeFlow f s x₀)) * (x - x₀)‖ := norm_add_le _ _
      _ ≤ (c / 2) * |t - t₀| + (c / 2) * |x - x₀| := add_le_add hterm_t hterm_x
      _ ≤ (c / 2) * ‖((t, x) : ℝ × ℝ) - (t₀, x₀)‖ + (c / 2) * ‖((t, x) : ℝ × ℝ) - (t₀, x₀)‖ := by gcongr
      _ = c * ‖((t, x) : ℝ × ℝ) - (t₀, x₀)‖ := by ring
  -- Now prove `∀ k : ℕ, ContDiff ℝ k (fun p => odeFlow f p.1 p.2)` by induction on `k`!
  rw [contDiff_infty]
  intro k
  induction k with
  | zero => exact contDiff_zero.mpr hcont_flow
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨fun p => (hhas_fd p).differentiableAt, by simp, ?_⟩
    have heq_fd : fderiv ℝ (fun q : ℝ × ℝ => odeFlow f q.1 q.2) =
        fun p => (f (p.1, odeFlow f p.1 p.2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (Real.exp (∫ s in (0 : ℝ)..p.1, fx (s, odeFlow f s p.2))) • ContinuousLinearMap.snd ℝ ℝ ℝ :=
      funext fun p => (hhas_fd p).fderiv
    rw [heq_fd]
    have h1 : ContDiff ℝ k (fun p : ℝ × ℝ => f (p.1, odeFlow f p.1 p.2)) :=
      (hf_cd.of_le (by exact_mod_cast le_top)).comp (contDiff_fst.prodMk ih)
    have h2 : ContDiff ℝ k (fun p : ℝ × ℝ => fx (p.1, odeFlow f p.1 p.2)) :=
      (hfx_cd.of_le (by exact_mod_cast le_top)).comp (contDiff_fst.prodMk ih)
    have h3 : ContDiff ℝ k (fun p : ℝ × ℝ => Real.exp (∫ s in (0 : ℝ)..p.1, fx (s, odeFlow f s p.2))) :=
      (Real.contDiff_exp.of_le (by exact_mod_cast le_top)).comp (contDiff_intervalIntegral_param k _ h2)
    exact (h1.smul contDiff_const).add (h3.smul contDiff_const)

/-! ## 3. Torus return lift existence, smoothness, and `C¹`-continuity -/

/-- Slope `dx/dt = vx / vt` of a smooth torus family `V` at parameter `lam`. -/
noncomputable def torusSlope (V : SmoothTorusFamily) (lam : ℝ) (p : ℝ × ℝ) : ℝ :=
  V.vx lam p.1 p.2 / V.vt lam p.1 p.2

lemma torusSlope_props {V : SmoothTorusFamily} (hpos : V.HasPosT) {lam : ℝ}
    (hlam : lam ∈ Icc (0 : ℝ) 1) :
    ContDiff ℝ ∞ (torusSlope V lam) ∧
    (∀ t x, torusSlope V lam (t + 1, x) = torusSlope V lam (t, x)) ∧
    (∀ t x, torusSlope V lam (t, x + 1) = torusSlope V lam (t, x)) ∧
    ∃ M K : NNReal,
      (∀ t x, ‖torusSlope V lam (t, x)‖ ≤ M) ∧
      (∀ t, LipschitzWith K (fun x => torusSlope V lam (t, x))) := by
  have hslice_cd : ContDiff ℝ ∞ (fun p : ℝ × ℝ => V.vec (lam, p.1, p.2)) := by
    have hmaps : MapsTo (fun p : ℝ × ℝ => (lam, p.1, p.2)) Set.univ torusFamilyDom :=
      fun p _ => ⟨hlam, trivial⟩
    have hcomp := V.smooth.comp_contDiff (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd))
      (fun p => hmaps (mem_univ p))
    exact hcomp
  have hvt_cd : ContDiff ℝ ∞ (fun p : ℝ × ℝ => V.vt lam p.1 p.2) := contDiff_fst.comp hslice_cd
  have hvx_cd : ContDiff ℝ ∞ (fun p : ℝ × ℝ => V.vx lam p.1 p.2) := contDiff_snd.comp hslice_cd
  have hslope_cd : ContDiff ℝ ∞ (torusSlope V lam) :=
    hvx_cd.div hvt_cd (fun p => ne_of_gt (hpos lam hlam p.1 p.2))
  have hper_t : ∀ t x, torusSlope V lam (t + 1, x) = torusSlope V lam (t, x) := fun t x => by
    unfold torusSlope SmoothTorusFamily.vx SmoothTorusFamily.vt
    rw [V.periodic_t]
  have hper_x : ∀ t x, torusSlope V lam (t, x + 1) = torusSlope V lam (t, x) := fun t x => by
    unfold torusSlope SmoothTorusFamily.vx SmoothTorusFamily.vt
    rw [V.periodic_x]
  have hper_red : ∀ (g : ℝ × ℝ → ℝ),
      (∀ t x, g (t + 1, x) = g (t, x)) → (∀ t x, g (t, x + 1) = g (t, x)) →
      ∀ t x, g (t, x) = g (Int.fract t, Int.fract x) := by
    intro g hgt hgx t x
    have ht : ∀ n : ℤ, g (t + n, x) = g (t, x) := fun n => by
      induction n using Int.induction_on with
      | zero => simp
      | succ n ih => rw [Int.cast_add, Int.cast_one, ← add_assoc, hgt, ih]
      | pred n ih =>
        have hstep := hgt (t + (-(n : ℝ) - 1)) x
        have heq1 : t + (-(n : ℝ) - 1) + 1 = t + (↑(-(n : ℤ)) : ℝ) := by push_cast; ring
        have heq2 : t + (↑(-(n : ℤ) - 1) : ℝ) = t + (-(n : ℝ) - 1) := by push_cast; ring
        rw [heq2, ← hstep, heq1, ih]
    have hx : ∀ n : ℤ, g (Int.fract t, x + n) = g (Int.fract t, x) := fun n => by
      induction n using Int.induction_on with
      | zero => simp
      | succ n ih => rw [Int.cast_add, Int.cast_one, ← add_assoc, hgx, ih]
      | pred n ih =>
        have hstep := hgx (Int.fract t) (x + (-(n : ℝ) - 1))
        have heq1 : x + (-(n : ℝ) - 1) + 1 = x + (↑(-(n : ℤ)) : ℝ) := by push_cast; ring
        have heq2 : x + (↑(-(n : ℤ) - 1) : ℝ) = x + (-(n : ℝ) - 1) := by push_cast; ring
        rw [heq2, ← hstep, heq1, ih]
    have h1 : g (Int.fract t, x) = g (t, x) := by
      have : Int.fract t = t + ((-⌊t⌋ : ℤ) : ℝ) := by simp [Int.fract, sub_eq_add_neg]
      rw [this, ht (-⌊t⌋)]
    have h2 : g (Int.fract t, Int.fract x) = g (Int.fract t, x) := by
      have : Int.fract x = x + ((-⌊x⌋ : ℤ) : ℝ) := by simp [Int.fract, sub_eq_add_neg]
      rw [this, hx (-⌊x⌋)]
    rw [h2, h1]
  have hcube : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M₀, hM₀⟩ := hcube.exists_bound_of_continuousOn hslope_cd.continuous.continuousOn
  let M : NNReal := ⟨max M₀ 0, le_max_right _ _⟩
  have hM_bdd : ∀ t x, ‖torusSlope V lam (t, x)‖ ≤ M := fun t x => by
    rw [hper_red _ hper_t hper_x t x]
    have hmem : (Int.fract t, Int.fract x) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
      ⟨⟨Int.fract_nonneg t, le_of_lt (Int.fract_lt_one t)⟩,
       ⟨Int.fract_nonneg x, le_of_lt (Int.fract_lt_one x)⟩⟩
    exact le_trans (hM₀ _ hmem) (le_max_left M₀ 0)
  -- Partial derivative `∂_x slope` is also continuous & `1`-periodic, hence bounded by `K`!
  let sx : ℝ × ℝ → ℝ := fun p => deriv (fun y => torusSlope V lam (p.1, y)) p.2
  have hsx_cont : Continuous sx := by
    have heq : sx = fun p => fderiv ℝ (torusSlope V lam) p (0, 1) := by
      funext ⟨s, y⟩
      have h1 : HasFDerivAt (torusSlope V lam) (fderiv ℝ (torusSlope V lam) (s, y)) (s, y) :=
        (hslope_cd.differentiable (by simp)).differentiableAt.hasFDerivAt
      have h2 : HasDerivAt (fun u : ℝ => (s, u)) ((0 : ℝ), (1 : ℝ)) y :=
        (hasDerivAt_const y s).prodMk (hasDerivAt_id y)
      exact (h1.comp_hasDerivAt y h2).deriv
    rw [heq]; exact (hslope_cd.continuous_fderiv (by simp)).clm_apply continuous_const
  have hsx_per_t : ∀ t x, sx (t + 1, x) = sx (t, x) := fun t x => by
    dsimp only [sx]; congr 1; funext y; exact hper_t t y
  have hsx_per_x : ∀ t x, sx (t, x + 1) = sx (t, x) := fun t x => by
    dsimp only [sx]
    have h1 : (fun y => torusSlope V lam (t, y)) = fun y => torusSlope V lam (t, y + 1) :=
      funext fun y => (hper_x t y).symm
    conv_rhs => rw [h1]
    exact (deriv_comp_add_const (fun y => torusSlope V lam (t, y)) 1 x).symm
  obtain ⟨K₀, hK₀⟩ := hcube.exists_bound_of_continuousOn hsx_cont.continuousOn
  let K : NNReal := ⟨max K₀ 0, le_max_right _ _⟩
  have hK_lip : ∀ t, LipschitzWith K (fun x => torusSlope V lam (t, x)) := by
    intro t
    refine lipschitzWith_of_nnNorm_deriv_le (fun x => ?_) (fun x => ?_)
    · exact ((hslope_cd.differentiable (by simp)).comp (differentiable_const t |>.prodMk differentiable_id)).differentiableAt
    · change ‖sx (t, x)‖ ≤ (K : ℝ)
      rw [hper_red sx hsx_per_t hsx_per_x t x]
      have hmem : (Int.fract t, Int.fract x) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
        ⟨⟨Int.fract_nonneg t, le_of_lt (Int.fract_lt_one t)⟩,
         ⟨Int.fract_nonneg x, le_of_lt (Int.fract_lt_one x)⟩⟩
      exact le_trans (hK₀ _ hmem) (le_max_left K₀ 0)
  exact ⟨hslope_cd, hper_t, hper_x, M, K, hM_bdd, hK_lip⟩

/-- Every `V` with `V.HasPosT` at `lam ∈ [0, 1]` has a unique return lift `torusReturnLift V lam`,
given explicitly by `odeFlow (torusSlope V lam) 1`, and it is a `C^∞` circle diffeomorphism lift. -/
theorem torusReturnLift_spec {V : SmoothTorusFamily} (hpos : V.HasPosT)
    {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) :
    IsTorusReturnLift V lam (torusReturnLift V lam) ∧
    (∀ x : ℝ, torusReturnLift V lam x = odeFlow (torusSlope V lam) 1 x) ∧
    IsSmoothCircleDiffeoLift (torusReturnLift V lam) ∧
    (∀ P : CircleDeg1Lift, IsTorusReturnLift V lam P → P = torusReturnLift V lam) := by
  obtain ⟨hcd, hper_t, hper_x, M, K, hM_bdd, hK_lip⟩ := torusSlope_props hpos hlam
  have hf_cont : Continuous (torusSlope V lam) := hcd.continuous
  have hf_c1 : ContDiff ℝ 1 (torusSlope V lam) := hcd.of_le (by simp)
  have hderiv_pos : ∀ x : ℝ, 0 < deriv (fun y => odeFlow (torusSlope V lam) 1 y) x := fun x => by
    rw [(odeFlow_hasDerivAt_x hf_c1 hM_bdd hK_lip 1 x).deriv]
    exact Real.exp_pos _
  let P0 : CircleDeg1Lift :=
    { toFun := fun x => odeFlow (torusSlope V lam) 1 x
      monotone' := monotone_of_deriv_nonneg
        (fun x => (odeFlow_hasDerivAt_x hf_c1 hM_bdd hK_lip 1 x).differentiableAt)
        (fun x => le_of_lt (hderiv_pos x))
      map_add_one' := fun x => odeFlow_add_one hf_cont hM_bdd hK_lip hper_x 1 x }
  have hP0_ret : IsTorusReturnLift V lam P0 := fun x₀ =>
    ⟨fun t => odeFlow (torusSlope V lam) t x₀,
      (odeFlow_spec hf_cont hM_bdd hK_lip x₀).1, rfl,
      fun t _ => (odeFlow_spec hf_cont hM_bdd hK_lip x₀).2 t⟩
  have huniq : ∀ P : CircleDeg1Lift, IsTorusReturnLift V lam P → P = P0 := by
    intro P hP
    ext x₀
    obtain ⟨x, hx0, hx1, hxd⟩ := hP x₀
    rw [← hx1]
    exact odeFlow_eq_of_Icc hf_cont hM_bdd hK_lip hx0 hxd 1 ⟨zero_le_one, le_rfl⟩
  have hex : ∃ P : CircleDeg1Lift, IsTorusReturnLift V lam P := ⟨P0, hP0_ret⟩
  have hchoose_eq : torusReturnLift V lam = P0 := by
    have h1 : IsTorusReturnLift V lam (torusReturnLift V lam) := by
      have hdef : torusReturnLift V lam = Classical.choose hex := by simp [torusReturnLift, hex]
      rw [hdef]
      exact Classical.choose_spec hex
    exact huniq _ h1
  rw [hchoose_eq]
  refine ⟨hP0_ret, fun _ => rfl, ⟨?_, fun x => P0.map_add_one' x, hderiv_pos⟩, huniq⟩
  exact (odeFlow_contDiff_infty hcd hM_bdd hK_lip).comp (contDiff_const.prodMk contDiff_id)

/-! ## 4. `C⁰`-continuity of `translationNumber` and joint `C¹`-continuity of `torusReturnLift` -/

/-- `C⁰`-continuity of `CircleDeg1Lift.translationNumber`: if `f : CircleDeg1Lift` is
continuous, then every `g : CircleDeg1Lift` uniformly close to `f` has `translationNumber`
close to `f.translationNumber`. -/
theorem translationNumber_continuous_C0 {f : CircleDeg1Lift} (hf : Continuous f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ g : CircleDeg1Lift, Continuous g →
      (∀ x : ℝ, |g x - f x| < δ) →
      |g.translationNumber - f.translationNumber| < ε := by
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (2 / ε)
  set n := n₀ + 1
  have hn_pos : 0 < n := Nat.succ_pos n₀
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have h2_div : 2 / (n : ℝ) < ε := by
    rw [div_lt_iff₀ hnR]
    have h1 : 2 / ε < (n : ℝ) := lt_trans hn₀ (by exact_mod_cast Nat.lt_succ_self n₀)
    rwa [div_lt_iff₀ hε, mul_comm] at h1
  set p : ℤ := ⌊(n : ℝ) * f.translationNumber⌋
  have hp_le : (p : ℝ) ≤ (n : ℝ) * f.translationNumber := Int.floor_le _
  have hp_lt : (n : ℝ) * f.translationNumber < (p : ℝ) + 1 := Int.lt_floor_add_one _
  have hfn_low : ((p - 1 : ℤ) : ℝ) < (f ^ n).translationNumber := by
    rw [CircleDeg1Lift.translationNumber_pow]; push_cast; linarith
  have hfn_high : (f ^ n).translationNumber < ((p + 1 : ℤ) : ℝ) := by
    rw [CircleDeg1Lift.translationNumber_pow]; push_cast; linarith
  -- By `lt_map_of_int_lt_translationNumber` & `map_lt_of_translationNumber_lt_int`,
  -- `x + (p - 1) < (f ^ n) x < x + (p + 1)` for ALL `x`, with a uniform margin `η > 0`
  -- by compactness of `[0, 1]` and `1`-periodicity of `x ↦ (f ^ n) x - x`!
  have hfn_cont : Continuous (f ^ n) := by
    rw [CircleDeg1Lift.coe_pow]
    induction n with
    | zero => exact continuous_id
    | succ m ih => rw [Function.iterate_succ']; exact hf.comp ih
  have hdisp_per : ∀ x : ℝ, (f ^ n) (x + 1) - (x + 1) = (f ^ n) x - x := fun x => by
    rw [(f ^ n).map_add_one]; ring
  obtain ⟨x_min, hx_min_mem, hx_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨(0 : ℝ), ⟨le_rfl, zero_le_one⟩⟩
      (hfn_cont.sub continuous_id).continuousOn
  obtain ⟨x_max, hx_max_mem, hx_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), ⟨le_rfl, zero_le_one⟩⟩
      (hfn_cont.sub continuous_id).continuousOn
  have hgap1 : ((p - 1 : ℤ) : ℝ) < (f ^ n) x_min - x_min := by
    linarith [(f ^ n).lt_map_of_int_lt_translationNumber hfn_low x_min]
  have hgap2 : (f ^ n) x_max - x_max < ((p + 1 : ℤ) : ℝ) := by
    linarith [(f ^ n).map_lt_of_translationNumber_lt_int hfn_high x_max]
  set η := min ((f ^ n) x_min - x_min - ((p - 1 : ℤ) : ℝ)) (((p + 1 : ℤ) : ℝ) - ((f ^ n) x_max - x_max))
  have hη_pos : 0 < η := lt_min (sub_pos.mpr hgap1) (sub_pos.mpr hgap2)
  have hfn_margin : ∀ x : ℝ,
      x + ((p - 1 : ℤ) : ℝ) + η ≤ (f ^ n) x ∧ (f ^ n) x ≤ x + ((p + 1 : ℤ) : ℝ) - η := by
    intro x
    have hper_int : ∀ m : ℤ, (f ^ n) (x + m) - (x + m) = (f ^ n) x - x := fun m => by
      rw [(f ^ n).map_add_int]; ring
    have hred : (f ^ n) x - x = (f ^ n) (Int.fract x) - Int.fract x := by
      have : Int.fract x = x + ((-⌊x⌋ : ℤ) : ℝ) := by simp [Int.fract, sub_eq_add_neg]
      rw [this, hper_int]
    have hfx_mem : Int.fract x ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg x, le_of_lt (Int.fract_lt_one x)⟩
    have hlo : (f ^ n) x_min - x_min ≤ (f ^ n) x - x := by rw [hred]; exact hx_min hfx_mem
    have hhi : (f ^ n) x - x ≤ (f ^ n) x_max - x_max := by rw [hred]; exact hx_max hfx_mem
    constructor
    · linarith [min_le_left ((f ^ n) x_min - x_min - ((p - 1 : ℤ) : ℝ)) (((p + 1 : ℤ) : ℝ) - ((f ^ n) x_max - x_max))]
    · linarith [min_le_right ((f ^ n) x_min - x_min - ((p - 1 : ℤ) : ℝ)) (((p + 1 : ℤ) : ℝ) - ((f ^ n) x_max - x_max))]
  -- Uniform continuity of `f` on `ℝ` (from `1`-equivariance + compactness of `[0, 1]`):
  have hf_uc : UniformContinuous f := by
    rw [Metric.uniformContinuous_iff]
    intro r hr
    have huc2 := (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).uniformContinuousOn_of_continuous hf.continuousOn
    obtain ⟨δ, hδ, hδ_p⟩ := Metric.uniformContinuousOn_iff.mp huc2 r hr
    refine ⟨min δ (1 / 2), lt_min hδ (by norm_num), fun x y hxy => ?_⟩
    have hxy_half : |x - y| < 1 / 2 := by
      simpa [Real.dist_eq] using lt_of_lt_of_le hxy (min_le_right _ _)
    set k : ℤ := ⌊y⌋
    set x' := x - (k : ℝ)
    set y' := y - (k : ℝ)
    have hy'_mem : y' ∈ Icc (-1 : ℝ) 2 := by
      have h1 : 0 ≤ y' := sub_nonneg.mpr (Int.floor_le y)
      have h2 : y' < 1 := by dsimp only [y', k]; linarith [Int.lt_floor_add_one y]
      constructor <;> linarith
    have hx'_mem : x' ∈ Icc (-1 : ℝ) 2 := by
      have hdiff : x' - y' = x - y := by dsimp only [x', y']; ring
      rw [abs_lt] at hxy_half
      have h1 : 0 ≤ y' := sub_nonneg.mpr (Int.floor_le y)
      have h2 : y' < 1 := by dsimp only [y', k]; linarith [Int.lt_floor_add_one y]
      constructor <;> linarith
    have hdist' : dist x' y' < δ := by
      rw [Real.dist_eq, show x' - y' = x - y by dsimp only [x', y']; ring]
      simpa [Real.dist_eq] using lt_of_lt_of_le hxy (min_le_left _ _)
    have hshift : f x - f y = f x' - f y' := by
      have hx_eq : x = x' + (k : ℝ) := by dsimp only [x']; ring
      have hy_eq : y = y' + (k : ℝ) := by dsimp only [y']; ring
      rw [hx_eq, hy_eq, f.map_add_int, f.map_add_int]; ring
    rw [Real.dist_eq, hshift]
    simpa [Real.dist_eq] using hδ_p x' hx'_mem y' hy'_mem hdist'
  -- By induction on `k`, `∃ δ > 0`, `‖g - f‖_∞ < δ → ‖g^[k] - f^[k]‖_∞ < r`!
  have hiter_close : ∀ (k : ℕ) (r : ℝ), 0 < r →
      ∃ δ > 0, ∀ g : CircleDeg1Lift, (∀ x, |g x - f x| < δ) → ∀ x, |(g ^ k) x - (f ^ k) x| < r := by
    intro k
    induction k with
    | zero => intro r hr; exact ⟨1, zero_lt_one, fun g _ x => by simpa using hr⟩
    | succ k ih =>
      intro r hr
      obtain ⟨δ₁, hδ₁, hδ₁_uc⟩ := Metric.uniformContinuous_iff.mp hf_uc (r / 2) (half_pos hr)
      obtain ⟨δ₂, hδ₂, hδ₂_ih⟩ := ih δ₁ hδ₁
      refine ⟨min (r / 2) δ₂, lt_min (half_pos hr) hδ₂, fun g hg x => ?_⟩
      have h1 : |(g ^ k) x - (f ^ k) x| < δ₁ := hδ₂_ih g (fun y => lt_of_lt_of_le (hg y) (min_le_right _ _)) x
      have h2 : |f ((g ^ k) x) - f ((f ^ k) x)| < r / 2 := by
        simpa [Real.dist_eq] using hδ₁_uc (by simpa [Real.dist_eq] using h1)
      have h3 : |g ((g ^ k) x) - f ((g ^ k) x)| < r / 2 :=
        lt_of_lt_of_le (hg ((g ^ k) x)) (min_le_left _ _)
      have hpow_g : (g ^ (k + 1)) x = g ((g ^ k) x) := by
        rw [pow_succ', CircleDeg1Lift.coe_mul, Function.comp_apply]
      have hpow_f : (f ^ (k + 1)) x = f ((f ^ k) x) := by
        rw [pow_succ', CircleDeg1Lift.coe_mul, Function.comp_apply]
      rw [hpow_g, hpow_f]
      calc |g ((g ^ k) x) - f ((f ^ k) x)|
          = |(g ((g ^ k) x) - f ((g ^ k) x)) + (f ((g ^ k) x) - f ((f ^ k) x))| := by ring_nf
        _ ≤ |g ((g ^ k) x) - f ((g ^ k) x)| + |f ((g ^ k) x) - f ((f ^ k) x)| := abs_add_le _ _
        _ < r / 2 + r / 2 := add_lt_add h3 h2
        _ = r := add_halves r
  obtain ⟨δ, hδ, hδ_iter⟩ := hiter_close n η hη_pos
  refine ⟨δ, hδ, fun g hg_cont hg_close => ?_⟩
  have hgn_cont : Continuous (g ^ n) := by
    rw [CircleDeg1Lift.coe_pow]
    induction n with
    | zero => exact continuous_id
    | succ m ih => rw [Function.iterate_succ']; exact hg_cont.comp ih
  have hgn_low : ∀ x : ℝ, x + ((p - 1 : ℤ) : ℝ) < (g ^ n) x := fun x => by
    have h1 := (hfn_margin x).1
    have h2 := abs_lt.mp (hδ_iter g hg_close x)
    linarith
  have hgn_high : ∀ x : ℝ, (g ^ n) x < x + ((p + 1 : ℤ) : ℝ) := fun x => by
    have h1 := (hfn_margin x).2
    have h2 := abs_lt.mp (hδ_iter g hg_close x)
    linarith
  have hτ_low : ((p - 1 : ℤ) : ℝ) < (g ^ n).translationNumber :=
    (g ^ n).lt_translationNumber_of_forall_add_lt hgn_cont hgn_low
  have hτ_high : (g ^ n).translationNumber < ((p + 1 : ℤ) : ℝ) :=
    (g ^ n).translationNumber_lt_of_forall_lt_add hgn_cont hgn_high
  rw [CircleDeg1Lift.translationNumber_pow] at hτ_low hτ_high
  push_cast at hτ_low hτ_high
  have hdiff_lt : |(n : ℝ) * g.translationNumber - (n : ℝ) * f.translationNumber| < 2 := by
    rw [abs_lt]; constructor <;> linarith
  have hdiv : |g.translationNumber - f.translationNumber| < 2 / (n : ℝ) := by
    rw [lt_div_iff₀ hnR, mul_comm, ← abs_of_pos hnR, ← abs_mul, mul_sub]
    exact hdiff_lt
  exact lt_trans hdiv h2_div

set_option maxHeartbeats 800000 in
/-- Joint `C¹`-continuity of the return lift `(V, lam) ↦ torusReturnLift V lam`:
around any `(V₀, lam₀)` with `V₀.HasPosT` and `lam₀ ∈ [0, 1]`, for every `ε > 0` there is
`δ > 0` such that whenever `dist V V₀ < δ` and `lam ∈ [0, 1]` with `|lam - lam₀| < δ`:
1. `V.HasPosT`,
2. `∀ x, |torusReturnLift V lam x - torusReturnLift V₀ lam₀ x| < ε`, and
3. `∀ x, |deriv (torusReturnLift V lam) x - deriv (torusReturnLift V₀ lam₀) x| < ε`. -/
theorem torusReturnLift_C1_continuous {V₀ : SmoothTorusFamily} (hpos₀ : V₀.HasPosT)
    {lam₀ : ℝ} (hlam₀ : lam₀ ∈ Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (V : SmoothTorusFamily) (lam : ℝ),
      dist V V₀ < δ → lam ∈ Icc (0 : ℝ) 1 → |lam - lam₀| < δ →
      V.HasPosT ∧
      (∀ x : ℝ, |torusReturnLift V lam x - torusReturnLift V₀ lam₀ x| < ε) ∧
      (∀ x : ℝ, |deriv (torusReturnLift V lam) x - deriv (torusReturnLift V₀ lam₀) x| < ε) := by
  -- 1. Uniform positive lower bound `m₀ > 0` on `V₀.vt` over compact `torusUnitCube`:
  have hvt₀_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ => (V₀.vec p).1) torusUnitCube :=
    continuous_fst.comp_continuousOn (V₀.smooth.continuousOn.mono torusUnitCube_subset_dom)
  obtain ⟨p_min, hp_min_mem, hp_min⟩ := torusUnitCube_compact.exists_isMinOn torusUnitCube_nonempty hvt₀_cont
  set m₀ := (V₀.vec p_min).1
  have hm₀_pos : 0 < m₀ := hpos₀ p_min.1 hp_min_mem.1 p_min.2.1 p_min.2.2
  have hvt₀_ge : ∀ lam ∈ Icc (0 : ℝ) 1, ∀ t x, m₀ ≤ V₀.vt lam t x := by
    intro lam hlam t x
    have hper : V₀.vt lam t x = V₀.vt lam (Int.fract t) (Int.fract x) := by
      have ht : ∀ n : ℤ, V₀.vec (lam, t + n, x) = V₀.vec (lam, t, x) := fun n => by
        induction n using Int.induction_on with
        | zero => simp
        | succ n ih => rw [Int.cast_add, Int.cast_one, ← add_assoc, V₀.periodic_t, ih]
        | pred n ih =>
          have hstep := V₀.periodic_t lam (t + (-(n : ℝ) - 1)) x
          have h1 : t + (-(n : ℝ) - 1) + 1 = t + (↑(-(n : ℤ)) : ℝ) := by push_cast; ring
          have h2 : t + (↑(-(n : ℤ) - 1) : ℝ) = t + (-(n : ℝ) - 1) := by push_cast; ring
          rw [h2, ← hstep, h1, ih]
      have hx : ∀ n : ℤ, V₀.vec (lam, Int.fract t, x + n) = V₀.vec (lam, Int.fract t, x) := fun n => by
        induction n using Int.induction_on with
        | zero => simp
        | succ n ih => rw [Int.cast_add, Int.cast_one, ← add_assoc, V₀.periodic_x, ih]
        | pred n ih =>
          have hstep := V₀.periodic_x lam (Int.fract t) (x + (-(n : ℝ) - 1))
          have h1 : x + (-(n : ℝ) - 1) + 1 = x + (↑(-(n : ℤ)) : ℝ) := by push_cast; ring
          have h2 : x + (↑(-(n : ℤ) - 1) : ℝ) = x + (-(n : ℝ) - 1) := by push_cast; ring
          rw [h2, ← hstep, h1, ih]
      unfold SmoothTorusFamily.vt
      have h1 : V₀.vec (lam, Int.fract t, x) = V₀.vec (lam, t, x) := by
        have : Int.fract t = t + ((-⌊t⌋ : ℤ) : ℝ) := by simp [Int.fract, sub_eq_add_neg]
        rw [this, ht (-⌊t⌋)]
      have h2 : V₀.vec (lam, Int.fract t, Int.fract x) = V₀.vec (lam, Int.fract t, x) := by
        have : Int.fract x = x + ((-⌊x⌋ : ℤ) : ℝ) := by simp [Int.fract, sub_eq_add_neg]
        rw [this, hx (-⌊x⌋)]
      rw [h2, h1]
    rw [hper]
    exact hp_min ⟨hlam, ⟨⟨Int.fract_nonneg t, le_of_lt (Int.fract_lt_one t)⟩,
      ⟨Int.fract_nonneg x, le_of_lt (Int.fract_lt_one x)⟩⟩⟩
  -- Helper: small `dist V V₀` implies small `ckNorm 0 V V₀` and `ckNorm 1 V V₀`!
  have hdist_ck : ∀ (V : SmoothTorusFamily) (r : ℝ), 0 < r → r < 1 →
      dist V V₀ < (1 / 2 : ℝ) * r →
      SmoothTorusFamily.ckNorm 0 V V₀ < r ∧ SmoothTorusFamily.ckNorm 1 V V₀ < r := by
    intro V r hr hr1 hdist
    constructor
    · have h0 : (1 / 2 : ℝ) ^ 0 * min 1 (SmoothTorusFamily.ckNorm 0 V V₀) ≤ dist V V₀ :=
        (SmoothTorusFamily.summable_frechetDist V V₀).le_tsum 0
          (fun j _ => mul_nonneg (by positivity) (le_min zero_le_one (SmoothTorusFamily.ckNorm_nonneg j _ _)))
      rw [pow_zero, one_mul] at h0
      have hm : min 1 (SmoothTorusFamily.ckNorm 0 V V₀) < r := by linarith
      rcases min_choice 1 (SmoothTorusFamily.ckNorm 0 V V₀) with h1 | h2 <;> linarith
    · have h1 : (1 / 2 : ℝ) ^ 1 * min 1 (SmoothTorusFamily.ckNorm 1 V V₀) ≤ dist V V₀ :=
        (SmoothTorusFamily.summable_frechetDist V V₀).le_tsum 1
          (fun j _ => mul_nonneg (by positivity) (le_min zero_le_one (SmoothTorusFamily.ckNorm_nonneg j _ _)))
      rw [pow_one] at h1
      have hm : min 1 (SmoothTorusFamily.ckNorm 1 V V₀) < r := by linarith
      rcases min_choice 1 (SmoothTorusFamily.ckNorm 1 V V₀) with ha | hb <;> linarith
  -- Bound `V₀.vec` and its first derivative on `torusUnitCube`:
  obtain ⟨Mvec, hMvec⟩ := torusUnitCube_compact.exists_bound_of_continuousOn
    (V₀.smooth.continuousOn.mono torusUnitCube_subset_dom)
  obtain ⟨Mdf, hMdf⟩ := torusUnitCube_compact.exists_bound_of_continuousOn
    ((V₀.smooth.continuousOn_iteratedFDerivWithin (m := 1) (by simp) uniqueDiffOn_torusFamilyDom).mono
      torusUnitCube_subset_dom)
  set B₀ := max Mvec (max Mdf 1)
  have hB₀_pos : 0 < B₀ := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) (le_max_right _ _))
  -- Also uniform Lipschitz/continuity of `torusSlope V₀` and `∂_x (torusSlope V₀)` on `torusUnitCube`:
  obtain ⟨hcd₀, hper_t₀, hper_x₀, M₀, K₀, hM₀_bdd, hK₀_lip⟩ := torusSlope_props hpos₀ hlam₀
  -- Define `sx V lam t x := deriv (fun y => torusSlope V lam (t, y)) x`.
  -- Notice `sx V lam t x = (∂_x vx * vt - vx * ∂_x vt) / vt²`!
  -- Using `V₀.smooth` on compact `torusUnitCube`, `(lam, t, x) ↦ torusSlope V₀ lam (t, x)` and
  -- `(lam, t, x) ↦ sx V₀ lam t x` are uniformly continuous on `torusUnitCube`!
  let sxV : SmoothTorusFamily → ℝ → ℝ → ℝ → ℝ :=
    fun V lam t x => deriv (fun y => torusSlope V lam (t, y)) x
  have hsxV_formula : ∀ (V : SmoothTorusFamily) (hV : V.HasPosT) (lam : ℝ) (hlam : lam ∈ Icc (0 : ℝ) 1) (t x : ℝ),
      sxV V lam t x =
        ((fderivWithin ℝ V.vec torusFamilyDom (lam, t, x) (0, 0, 1)).2 * V.vt lam t x -
         V.vx lam t x * (fderivWithin ℝ V.vec torusFamilyDom (lam, t, x) (0, 0, 1)).1) /
        (V.vt lam t x) ^ 2 := by
    intro V hV lam hlam t x
    have hmem : (lam, t, x) ∈ torusFamilyDom := ⟨hlam, trivial⟩
    have hfd : HasFDerivWithinAt V.vec (fderivWithin ℝ V.vec torusFamilyDom (lam, t, x)) torusFamilyDom (lam, t, x) :=
      (V.smooth.differentiableOn (by simp) _ hmem).hasFDerivWithinAt
    have hpath : HasDerivAt (fun y : ℝ => (lam, t, y)) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) x :=
      (hasDerivAt_const x lam).prodMk ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))
    have hcomp : HasDerivAt (fun y : ℝ => V.vec (lam, t, y))
        (fderivWithin ℝ V.vec torusFamilyDom (lam, t, x) (0, 0, 1)) x :=
      hasDerivWithinAt_univ.mp (hfd.comp_hasDerivWithinAt x (hpath.hasDerivWithinAt (s := Set.univ))
        (fun y _ => (⟨hlam, trivial⟩ : (lam, t, y) ∈ torusFamilyDom)))
    have hvt_d : HasDerivAt (fun y => V.vt lam t y) (fderivWithin ℝ V.vec torusFamilyDom (lam, t, x) (0, 0, 1)).1 x :=
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt x hcomp
    have hvx_d : HasDerivAt (fun y => V.vx lam t y) (fderivWithin ℝ V.vec torusFamilyDom (lam, t, x) (0, 0, 1)).2 x :=
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt x hcomp
    exact (hvx_d.div hvt_d (ne_of_gt (hV lam hlam t x))).deriv
  -- Uniform continuity of `(lam, t, x) ↦ torusSlope V₀ lam (t, x)` and `sxV V₀` on `torusUnitCube`:
  have hslope₀_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ => torusSlope V₀ p.1 (p.2.1, p.2.2)) torusUnitCube := by
    have h1 := V₀.smooth.continuousOn.mono torusUnitCube_subset_dom
    exact (continuous_snd.comp_continuousOn h1).div (continuous_fst.comp_continuousOn h1)
      (fun p hp => ne_of_gt (hpos₀ p.1 hp.1 p.2.1 p.2.2))
  have hsx₀_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ => sxV V₀ p.1 p.2.1 p.2.2) torusUnitCube := by
    have h1 := V₀.smooth.continuousOn.mono torusUnitCube_subset_dom
    have hfd_cont : ContinuousOn (fun p => fderivWithin ℝ V₀.vec torusFamilyDom p (0, 0, 1)) torusUnitCube :=
      ((V₀.smooth.continuousOn_fderivWithin uniqueDiffOn_torusFamilyDom (by simp)).mono
        torusUnitCube_subset_dom).clm_apply continuousOn_const
    have hform : ContinuousOn (fun p : ℝ × ℝ × ℝ =>
        ((fderivWithin ℝ V₀.vec torusFamilyDom p (0, 0, 1)).2 * (V₀.vec p).1 -
         (V₀.vec p).2 * (fderivWithin ℝ V₀.vec torusFamilyDom p (0, 0, 1)).1) /
        ((V₀.vec p).1) ^ 2) torusUnitCube :=
      (((continuous_snd.comp_continuousOn hfd_cont).mul (continuous_fst.comp_continuousOn h1)).sub
        ((continuous_snd.comp_continuousOn h1).mul (continuous_fst.comp_continuousOn hfd_cont))).div
        ((continuous_fst.comp_continuousOn h1).pow 2)
        (fun p hp => pow_ne_zero 2 (ne_of_gt (hpos₀ p.1 hp.1 p.2.1 p.2.2)))
    exact hform.congr fun p hp => hsxV_formula V₀ hpos₀ p.1 hp.1 p.2.1 p.2.2
  have hsx₀_cont_wide : ContinuousOn (fun p : ℝ × ℝ × ℝ => sxV V₀ p.1 p.2.1 p.2.2)
      (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 2)) := by
    let Wcube : Set (ℝ × ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 2)
    have hWsub : Wcube ⊆ torusFamilyDom := fun p hp => ⟨hp.1, trivial⟩
    have h1 := V₀.smooth.continuousOn.mono hWsub
    have hfd_cont : ContinuousOn (fun p => fderivWithin ℝ V₀.vec torusFamilyDom p (0, 0, 1)) Wcube :=
      ((V₀.smooth.continuousOn_fderivWithin uniqueDiffOn_torusFamilyDom (by simp)).mono hWsub).clm_apply
        continuousOn_const
    have hform : ContinuousOn (fun p : ℝ × ℝ × ℝ =>
        ((fderivWithin ℝ V₀.vec torusFamilyDom p (0, 0, 1)).2 * (V₀.vec p).1 -
         (V₀.vec p).2 * (fderivWithin ℝ V₀.vec torusFamilyDom p (0, 0, 1)).1) /
        ((V₀.vec p).1) ^ 2) Wcube :=
      (((continuous_snd.comp_continuousOn hfd_cont).mul (continuous_fst.comp_continuousOn h1)).sub
        ((continuous_snd.comp_continuousOn h1).mul (continuous_fst.comp_continuousOn hfd_cont))).div
        ((continuous_fst.comp_continuousOn h1).pow 2)
        (fun p hp => pow_ne_zero 2 (ne_of_gt (hpos₀ p.1 hp.1 p.2.1 p.2.2)))
    exact hform.congr fun p hp => hsxV_formula V₀ hpos₀ p.1 hp.1 p.2.1 p.2.2
  -- Bound on `exp (∫_0^1 sxV V₀ lam₀ s (Φ₀ s x))` (`≤ exp K₀`)!
  set E₀ := Real.exp (K₀ : ℝ)
  have hE₀_pos : 0 < E₀ := Real.exp_pos _
  -- Target accuracy `η_s > 0` for `|slope V lam - slope V₀ lam₀|` and `|sxV V lam - sxV V₀ lam₀|`!
  set η_x := min (ε / (2 * E₀)) (1 : ℝ)
  have hηx_pos : 0 < η_x := lt_min (by positivity) zero_lt_one
  -- Uniform continuity of `sxV V₀` on `Icc 0 1 ×ˢ (Icc 0 1 ×ˢ Icc (-1) 2)`!
  have hsx₀_uc := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).uniformContinuousOn_of_continuous hsx₀_cont_wide
  have hslope₀_uc := torusUnitCube_compact.uniformContinuousOn_of_continuous hslope₀_cont
  set η_exp := min (ε / (4 * E₀ * Real.exp 1)) (1 / 2 : ℝ)
  have hηexp_pos : 0 < η_exp := lt_min (by positivity) (by norm_num)
  obtain ⟨δ_sx, hδ_sx, hδ_sx_prop⟩ := Metric.uniformContinuousOn_iff.mp hsx₀_uc (η_exp / 4) (by positivity)
  set η_flow := min (min (ε / (2 * E₀)) (δ_sx / 2)) (1 / 2 : ℝ)
  have hηflow_pos : 0 < η_flow := lt_min (lt_min (by positivity) (half_pos hδ_sx)) (by norm_num)
  set η_slope := min (η_flow / (2 * E₀)) (η_exp / 4)
  have hηslope_pos : 0 < η_slope := lt_min (by positivity) (by positivity)
  obtain ⟨δ_sl, hδ_sl, hδ_sl_prop⟩ := Metric.uniformContinuousOn_iff.mp hslope₀_uc (η_slope / 2) (half_pos hηslope_pos)
  -- Pick `r_ck > 0` small enough that `ckNorm 0 V V₀ < r_ck` and `ckNorm 1 V V₀ < r_ck` imply:
  -- (a) `V.vt ≥ m₀ / 2 > 0`,
  -- (b) `|torusSlope V lam - torusSlope V₀ lam| < η_slope / 2`,
  -- (c) `|sxV V lam - sxV V₀ lam| < η_exp / 4`!
  set C_rat := 64 * (B₀ + 1) ^ 3 / (m₀ ^ 4) + 1
  have hCrat_pos : 0 < C_rat := by positivity
  set r_ck := min (m₀ / 2) (min (1 / 2 : ℝ) (min (η_slope / (2 * C_rat)) (η_exp / (4 * C_rat))))
  have hr_pos : 0 < r_ck := lt_min (half_pos hm₀_pos) (lt_min (by norm_num) (lt_min (by positivity) (by positivity)))
  have hr_lt1 : r_ck < 1 := lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (by norm_num)
  set δ := min ((1 / 2 : ℝ) * r_ck) (min δ_sl (min δ_sx (1 / 2 : ℝ)))
  have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min hδ_sl (lt_min hδ_sx (by norm_num)))
  refine ⟨δ, hδ_pos, fun V lam hdist hlam hlam_close => ?_⟩
  obtain ⟨hck0, hck1⟩ := hdist_ck V r_ck hr_pos hr_lt1 (lt_of_lt_of_le hdist (min_le_left _ _))
  -- (1) `V.HasPosT` (and `V.vt ≥ m₀ / 2` everywhere on `torusFamilyDom`):
  have hV_vt_ge : ∀ l ∈ Icc (0 : ℝ) 1, ∀ t x, m₀ / 2 < V.vt l t x := by
    intro l hl t x
    have hle := SmoothTorusFamily.norm_iteratedFDerivWithin_le_ckNorm 0 V V₀ (p := (l, t, x)) ⟨hl, trivial⟩
    rw [norm_iteratedFDerivWithin_zero] at hle
    have hdiff : |V.vt l t x - V₀.vt l t x| ≤ ‖V.vec (l, t, x) - V₀.vec (l, t, x)‖ := by
      simpa [Real.norm_eq_abs, SmoothTorusFamily.vt] using norm_fst_le (V.vec (l, t, x) - V₀.vec (l, t, x))
    have hlt : |V.vt l t x - V₀.vt l t x| < m₀ / 2 :=
      lt_of_le_of_lt (le_trans hdiff hle) (lt_of_lt_of_le hck0 (min_le_left _ _))
    have hge := hvt₀_ge l hl t x
    linarith [(abs_lt.mp hlt).1]
  have hV_pos : V.HasPosT := fun l hl t x => lt_trans (half_pos hm₀_pos) (hV_vt_ge l hl t x)
  -- Helper: pointwise bounds on `V₀` and `V - V₀` at any `(lam, t, x)`:
  have hpt_bounds : ∀ t x : ℝ,
      |V.vt lam t x - V₀.vt lam t x| < r_ck ∧
      |V.vx lam t x - V₀.vx lam t x| < r_ck ∧
      ‖fderivWithin ℝ V.vec torusFamilyDom (lam, t, x) (0, 0, 1) -
       fderivWithin ℝ V₀.vec torusFamilyDom (lam, t, x) (0, 0, 1)‖ < r_ck ∧
      ‖V₀.vec (lam, t, x)‖ ≤ B₀ ∧
      ‖fderivWithin ℝ V₀.vec torusFamilyDom (lam, t, x) (0, 0, 1)‖ ≤ B₀ := by
    intro t x
    have hp : (lam, t, x) ∈ torusFamilyDom := ⟨hlam, trivial⟩
    have h0 := lt_of_le_of_lt (SmoothTorusFamily.norm_iteratedFDerivWithin_le_ckNorm 0 V V₀ hp) hck0
    rw [norm_iteratedFDerivWithin_zero] at h0
    have h1 := lt_of_le_of_lt (SmoothTorusFamily.norm_iteratedFDerivWithin_le_ckNorm 1 V V₀ hp) hck1
    rw [norm_iteratedFDerivWithin_one (h := uniqueDiffOn_torusFamilyDom _ hp)] at h1
    have hfsub : fderivWithin ℝ (fun q => V.vec q - V₀.vec q) torusFamilyDom (lam, t, x) =
        fderivWithin ℝ V.vec torusFamilyDom (lam, t, x) -
        fderivWithin ℝ V₀.vec torusFamilyDom (lam, t, x) :=
      fderivWithin_sub (uniqueDiffOn_torusFamilyDom _ hp)
        (V.smooth.differentiableOn (by simp) _ hp) (V₀.smooth.differentiableOn (by simp) _ hp)
    rw [hfsub] at h1
    have hfd_op : ‖fderivWithin ℝ V.vec torusFamilyDom (lam, t, x) (0, 0, 1) -
        fderivWithin ℝ V₀.vec torusFamilyDom (lam, t, x) (0, 0, 1)‖ < r_ck := by
      have hle := ContinuousLinearMap.le_opNorm
        (fderivWithin ℝ V.vec torusFamilyDom (lam, t, x) - fderivWithin ℝ V₀.vec torusFamilyDom (lam, t, x)) (0, 0, 1)
      have hnorm1 : ‖((0 : ℝ), (0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
      rw [hnorm1, mul_one] at hle
      exact lt_of_le_of_lt hle h1
    -- Periodicity of `V₀.vec` and `fderivWithin V₀.vec` for the `B₀` bounds:
    have hper_V0 : V₀.vec (lam, t, x) = V₀.vec (lam, Int.fract t, Int.fract x) := by
      have ht : ∀ n : ℤ, V₀.vec (lam, t + n, x) = V₀.vec (lam, t, x) := fun n => by
        induction n using Int.induction_on with
        | zero => simp
        | succ n ih => rw [Int.cast_add, Int.cast_one, ← add_assoc, V₀.periodic_t, ih]
        | pred n ih =>
          have hstep := V₀.periodic_t lam (t + (-(n : ℝ) - 1)) x
          have ha : t + (-(n : ℝ) - 1) + 1 = t + (↑(-(n : ℤ)) : ℝ) := by push_cast; ring
          have hb : t + (↑(-(n : ℤ) - 1) : ℝ) = t + (-(n : ℝ) - 1) := by push_cast; ring
          rw [hb, ← hstep, ha, ih]
      have hx : ∀ n : ℤ, V₀.vec (lam, Int.fract t, x + n) = V₀.vec (lam, Int.fract t, x) := fun n => by
        induction n using Int.induction_on with
        | zero => simp
        | succ n ih => rw [Int.cast_add, Int.cast_one, ← add_assoc, V₀.periodic_x, ih]
        | pred n ih =>
          have hstep := V₀.periodic_x lam (Int.fract t) (x + (-(n : ℝ) - 1))
          have ha : x + (-(n : ℝ) - 1) + 1 = x + (↑(-(n : ℤ)) : ℝ) := by push_cast; ring
          have hb : x + (↑(-(n : ℤ) - 1) : ℝ) = x + (-(n : ℝ) - 1) := by push_cast; ring
          rw [hb, ← hstep, ha, ih]
      have h1' : Int.fract t = t + ((-⌊t⌋ : ℤ) : ℝ) := by simp [Int.fract, sub_eq_add_neg]
      have h2' : Int.fract x = x + ((-⌊x⌋ : ℤ) : ℝ) := by simp [Int.fract, sub_eq_add_neg]
      rw [h2', hx, h1', ht]
    have hmem_c : (lam, Int.fract t, Int.fract x) ∈ torusUnitCube :=
      ⟨hlam, ⟨⟨Int.fract_nonneg t, le_of_lt (Int.fract_lt_one t)⟩,
        ⟨Int.fract_nonneg x, le_of_lt (Int.fract_lt_one x)⟩⟩⟩
    have hB_vec : ‖V₀.vec (lam, t, x)‖ ≤ B₀ := by
      rw [hper_V0]; exact le_trans (hMvec _ hmem_c) (le_max_left _ _)
    have hB_fd : ‖fderivWithin ℝ V₀.vec torusFamilyDom (lam, t, x) (0, 0, 1)‖ ≤ B₀ := by
      have hper_d : ‖iteratedFDerivWithin ℝ 1 V₀.vec torusFamilyDom (lam, t, x)‖ =
          ‖iteratedFDerivWithin ℝ 1 V₀.vec torusFamilyDom (lam, Int.fract t, Int.fract x)‖ := by
        have ht : ∀ (n : ℤ) (a b : ℝ),
            iteratedFDerivWithin ℝ 1 V₀.vec torusFamilyDom (lam, a + n, b) =
              iteratedFDerivWithin ℝ 1 V₀.vec torusFamilyDom (lam, a, b) := fun n a b => by
          induction n using Int.induction_on generalizing a with
          | zero => simp
          | succ n ih =>
            have hstep := iteratedFDerivWithin_torusFamilyDom_add_shift (k := 1) (f := V₀.vec) (c := (0, 1, 0)) rfl
              (fun ⟨l, u, v⟩ => by simpa [Prod.add_def] using V₀.periodic_t l u v) (lam, a + (n : ℝ), b)
            have heq : (lam, a + (n : ℝ), b) + (0, 1, 0) = (lam, a + (((n : ℤ) + 1 : ℤ) : ℝ), b) := by ext <;> simp [add_assoc]
            rw [← heq, hstep]; exact ih a
          | pred n ih =>
            have hstep := iteratedFDerivWithin_torusFamilyDom_add_shift (k := 1) (f := V₀.vec) (c := (0, 1, 0)) rfl
              (fun ⟨l, u, v⟩ => by simpa [Prod.add_def] using V₀.periodic_t l u v) (lam, a + (-(n : ℝ) - 1), b)
            have heq1 : (lam, a + (-(n : ℝ) - 1), b) + (0, 1, 0) = (lam, a + (↑(-(n : ℤ)) : ℝ), b) := by ext <;> simp; ring
            have heq2 : a + (↑(-(n : ℤ) - 1) : ℝ) = a + (-(n : ℝ) - 1) := by push_cast; ring
            rw [heq2, ← hstep, heq1, ih]
        have hx : ∀ (n : ℤ) (a b : ℝ),
            iteratedFDerivWithin ℝ 1 V₀.vec torusFamilyDom (lam, a, b + n) =
              iteratedFDerivWithin ℝ 1 V₀.vec torusFamilyDom (lam, a, b) := fun n a b => by
          induction n using Int.induction_on generalizing b with
          | zero => simp
          | succ n ih =>
            have hstep := iteratedFDerivWithin_torusFamilyDom_add_shift (k := 1) (f := V₀.vec) (c := (0, 0, 1)) rfl
              (fun ⟨l, u, v⟩ => by simpa [Prod.add_def] using V₀.periodic_x l u v) (lam, a, b + (n : ℝ))
            have heq : (lam, a, b + (n : ℝ)) + (0, 0, 1) = (lam, a, b + (((n : ℤ) + 1 : ℤ) : ℝ)) := by ext <;> simp [add_assoc]
            rw [← heq, hstep]; exact ih b
          | pred n ih =>
            have hstep := iteratedFDerivWithin_torusFamilyDom_add_shift (k := 1) (f := V₀.vec) (c := (0, 0, 1)) rfl
              (fun ⟨l, u, v⟩ => by simpa [Prod.add_def] using V₀.periodic_x l u v) (lam, a, b + (-(n : ℝ) - 1))
            have heq1 : (lam, a, b + (-(n : ℝ) - 1)) + (0, 0, 1) = (lam, a, b + (↑(-(n : ℤ)) : ℝ)) := by ext <;> simp; ring
            have heq2 : b + (↑(-(n : ℤ) - 1) : ℝ) = b + (-(n : ℝ) - 1) := by push_cast; ring
            rw [heq2, ← hstep, heq1, ih]
        have h1' : Int.fract t = t + ((-⌊t⌋ : ℤ) : ℝ) := by simp [Int.fract, sub_eq_add_neg]
        have h2' : Int.fract x = x + ((-⌊x⌋ : ℤ) : ℝ) := by simp [Int.fract, sub_eq_add_neg]
        rw [h2', hx, h1', ht]
      have hle := ContinuousLinearMap.le_opNorm (fderivWithin ℝ V₀.vec torusFamilyDom (lam, t, x)) (0, 0, 1)
      have hnorm1 : ‖((0 : ℝ), (0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
      rw [hnorm1, mul_one, ← norm_iteratedFDerivWithin_one (h := uniqueDiffOn_torusFamilyDom _ hp), hper_d] at hle
      exact le_trans hle (le_trans (hMdf _ hmem_c) (le_trans (le_max_left _ _) (le_max_right _ _)))
    refine ⟨?_, ?_, hfd_op, hB_vec, hB_fd⟩
    · exact lt_of_le_of_lt (by simpa [Real.norm_eq_abs, SmoothTorusFamily.vt] using norm_fst_le (V.vec (lam, t, x) - V₀.vec (lam, t, x))) h0
    · exact lt_of_le_of_lt (by simpa [Real.norm_eq_abs, SmoothTorusFamily.vx] using norm_snd_le (V.vec (lam, t, x) - V₀.vec (lam, t, x))) h0
  -- (2) Uniform closeness of `torusSlope V lam` to `torusSlope V₀ lam₀` (within `η_slope`):
  have hslope_close : ∀ t x : ℝ, |torusSlope V lam (t, x) - torusSlope V₀ lam₀ (t, x)| < η_slope := by
    intro t x
    obtain ⟨hdt, hdx, _, hBvec, _⟩ := hpt_bounds t x
    have hv0_t : m₀ ≤ V₀.vt lam t x := hvt₀_ge lam hlam t x
    have hv_t : m₀ / 2 < V.vt lam t x := hV_vt_ge lam hlam t x
    have hv0_x : |V₀.vx lam t x| ≤ B₀ :=
      le_trans (by simpa [Real.norm_eq_abs, SmoothTorusFamily.vx] using norm_snd_le (V₀.vec (lam, t, x))) hBvec
    have hvt0_le : |V₀.vt lam t x| ≤ B₀ :=
      le_trans (by simpa [Real.norm_eq_abs, SmoothTorusFamily.vt] using norm_fst_le (V₀.vec (lam, t, x))) hBvec
    have hstep1 : |torusSlope V lam (t, x) - torusSlope V₀ lam (t, x)| < η_slope / 2 := by
      unfold torusSlope
      have hne1 : V.vt lam t x ≠ 0 := ne_of_gt (lt_trans (half_pos hm₀_pos) hv_t)
      have hne2 : V₀.vt lam t x ≠ 0 := ne_of_gt (lt_of_lt_of_le hm₀_pos hv0_t)
      have hrew : V.vx lam t x / V.vt lam t x - V₀.vx lam t x / V₀.vt lam t x =
          ((V.vx lam t x - V₀.vx lam t x) * V₀.vt lam t x -
           V₀.vx lam t x * (V.vt lam t x - V₀.vt lam t x)) / (V.vt lam t x * V₀.vt lam t x) := by
        field_simp [hne1, hne2]; ring
      rw [hrew, abs_div, abs_of_pos (mul_pos (lt_trans (half_pos hm₀_pos) hv_t) (lt_of_lt_of_le hm₀_pos hv0_t))]
      have hnum : |(V.vx lam t x - V₀.vx lam t x) * V₀.vt lam t x -
          V₀.vx lam t x * (V.vt lam t x - V₀.vt lam t x)| ≤ 2 * B₀ * r_ck := by
        calc _ ≤ |(V.vx lam t x - V₀.vx lam t x) * V₀.vt lam t x| +
                |V₀.vx lam t x * (V.vt lam t x - V₀.vt lam t x)| := abs_sub _ _
          _ = |V.vx lam t x - V₀.vx lam t x| * |V₀.vt lam t x| +
              |V₀.vx lam t x| * |V.vt lam t x - V₀.vt lam t x| := by rw [abs_mul, abs_mul]
          _ ≤ r_ck * B₀ + B₀ * r_ck := add_le_add
              (mul_le_mul (le_of_lt hdx) hvt0_le (abs_nonneg _) (le_of_lt hr_pos))
              (mul_le_mul hv0_x (le_of_lt hdt) (abs_nonneg _) (le_of_lt hB₀_pos))
          _ = 2 * B₀ * r_ck := by ring
      have hden : m₀ ^ 2 / 2 ≤ V.vt lam t x * V₀.vt lam t x := by nlinarith
      have hdiv_le : (2 * B₀ * r_ck) / (V.vt lam t x * V₀.vt lam t x) ≤ 4 * B₀ / m₀ ^ 2 * r_ck := by
        rw [div_le_iff₀ (mul_pos (lt_trans (half_pos hm₀_pos) hv_t) (lt_of_lt_of_le hm₀_pos hv0_t))]
        have h1 : 4 * B₀ / m₀ ^ 2 * (m₀ ^ 2 / 2) = 2 * B₀ := by field_simp [ne_of_gt hm₀_pos]; ring
        have h2 : 4 * B₀ / m₀ ^ 2 * (V.vt lam t x * V₀.vt lam t x) ≥ 2 * B₀ := by
          have := mul_le_mul_of_nonneg_left hden (show (0 : ℝ) ≤ 4 * B₀ / m₀ ^ 2 by positivity)
          linarith
        nlinarith [le_of_lt hr_pos]
      have hC_ge : 4 * B₀ / m₀ ^ 2 < C_rat := by
        dsimp only [C_rat]
        have hm₀_le_B : m₀ ≤ B₀ := le_trans hv0_t (le_trans (le_abs_self _) hvt0_le)
        have hm2 : m₀ ^ 2 ≤ B₀ ^ 2 := by nlinarith
        have h1 : 4 * B₀ / m₀ ^ 2 ≤ 64 * (B₀ + 1) ^ 3 / m₀ ^ 4 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hcore : 4 * B₀ * m₀ ^ 2 ≤ 64 * (B₀ + 1) ^ 3 := by
            have hcube : B₀ * m₀ ^ 2 ≤ (B₀ + 1) ^ 3 := by
              have h3 : B₀ ^ 3 ≤ (B₀ + 1) ^ 3 := by nlinarith [sq_nonneg B₀, le_of_lt hB₀_pos]
              have h4 : B₀ * m₀ ^ 2 ≤ B₀ * B₀ ^ 2 := mul_le_mul_of_nonneg_left hm2 (le_of_lt hB₀_pos)
              linarith [show B₀ * B₀ ^ 2 = B₀ ^ 3 by ring]
            linarith [show (0 : ℝ) ≤ (B₀ + 1) ^ 3 by positivity]
          have := mul_le_mul_of_nonneg_right hcore (sq_nonneg m₀)
          linarith [show 4 * B₀ * m₀ ^ 2 * m₀ ^ 2 = 4 * B₀ * m₀ ^ 4 by ring]
        linarith
      have hr_le : r_ck ≤ η_slope / (2 * C_rat) :=
        le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
      calc _ ≤ (2 * B₀ * r_ck) / (V.vt lam t x * V₀.vt lam t x) :=
            div_le_div_of_nonneg_right hnum (le_of_lt (mul_pos (lt_trans (half_pos hm₀_pos) hv_t) (lt_of_lt_of_le hm₀_pos hv0_t)))
        _ ≤ 4 * B₀ / m₀ ^ 2 * r_ck := hdiv_le
        _ < C_rat * r_ck := mul_lt_mul_of_pos_right hC_ge hr_pos
        _ ≤ C_rat * (η_slope / (2 * C_rat)) := mul_le_mul_of_nonneg_left hr_le (le_of_lt hCrat_pos)
        _ = η_slope / 2 := by field_simp [ne_of_gt hCrat_pos]
    have hstep2 : |torusSlope V₀ lam (t, x) - torusSlope V₀ lam₀ (t, x)| < η_slope / 2 := by
      have hper1 := (torusSlope_props hpos₀ hlam).2.1
      have hper2 := (torusSlope_props hpos₀ hlam).2.2.1
      have hred : ∀ l ∈ Icc (0 : ℝ) 1, torusSlope V₀ l (t, x) = torusSlope V₀ l (Int.fract t, Int.fract x) := by
        intro l hl
        have ht_p := (torusSlope_props hpos₀ hl).2.1
        have hx_p := (torusSlope_props hpos₀ hl).2.2.1
        have hti : ∀ n : ℤ, torusSlope V₀ l (t + n, x) = torusSlope V₀ l (t, x) := fun n => by
          induction n using Int.induction_on with
          | zero => simp
          | succ n ih => rw [Int.cast_add, Int.cast_one, ← add_assoc, ht_p, ih]
          | pred n ih =>
            have hs := ht_p (t + (-(n : ℝ) - 1)) x
            have ha : t + (-(n : ℝ) - 1) + 1 = t + (↑(-(n : ℤ)) : ℝ) := by push_cast; ring
            have hb : t + (↑(-(n : ℤ) - 1) : ℝ) = t + (-(n : ℝ) - 1) := by push_cast; ring
            rw [hb, ← hs, ha, ih]
        have hxi : ∀ n : ℤ, torusSlope V₀ l (Int.fract t, x + n) = torusSlope V₀ l (Int.fract t, x) := fun n => by
          induction n using Int.induction_on with
          | zero => simp
          | succ n ih => rw [Int.cast_add, Int.cast_one, ← add_assoc, hx_p, ih]
          | pred n ih =>
            have hs := hx_p (Int.fract t) (x + (-(n : ℝ) - 1))
            have ha : x + (-(n : ℝ) - 1) + 1 = x + (↑(-(n : ℤ)) : ℝ) := by push_cast; ring
            have hb : x + (↑(-(n : ℤ) - 1) : ℝ) = x + (-(n : ℝ) - 1) := by push_cast; ring
            rw [hb, ← hs, ha, ih]
        have h1' : Int.fract t = t + ((-⌊t⌋ : ℤ) : ℝ) := by simp [Int.fract, sub_eq_add_neg]
        have h2' : Int.fract x = x + ((-⌊x⌋ : ℤ) : ℝ) := by simp [Int.fract, sub_eq_add_neg]
        rw [h2', hxi, h1', hti]
      rw [hred lam hlam, hred lam₀ hlam₀]
      have hmem1 : (lam, Int.fract t, Int.fract x) ∈ torusUnitCube :=
        ⟨hlam, ⟨⟨Int.fract_nonneg t, le_of_lt (Int.fract_lt_one t)⟩,
          ⟨Int.fract_nonneg x, le_of_lt (Int.fract_lt_one x)⟩⟩⟩
      have hmem0 : (lam₀, Int.fract t, Int.fract x) ∈ torusUnitCube :=
        ⟨hlam₀, ⟨⟨Int.fract_nonneg t, le_of_lt (Int.fract_lt_one t)⟩,
          ⟨Int.fract_nonneg x, le_of_lt (Int.fract_lt_one x)⟩⟩⟩
      have hd : dist (lam, Int.fract t, Int.fract x) (lam₀, Int.fract t, Int.fract x) < δ_sl := by
        change max (dist lam lam₀) (max (dist _ _) (dist _ _)) < δ_sl
        rw [dist_self, dist_self, max_self, max_eq_left dist_nonneg, Real.dist_eq]
        exact lt_of_lt_of_le hlam_close (le_trans (min_le_right _ _) (min_le_left _ _))
      simpa [Real.dist_eq] using hδ_sl_prop _ hmem1 _ hmem0 hd
    calc |torusSlope V lam (t, x) - torusSlope V₀ lam₀ (t, x)|
        = |(torusSlope V lam (t, x) - torusSlope V₀ lam (t, x)) +
           (torusSlope V₀ lam (t, x) - torusSlope V₀ lam₀ (t, x))| := by ring_nf
      _ ≤ |torusSlope V lam (t, x) - torusSlope V₀ lam (t, x)| +
          |torusSlope V₀ lam (t, x) - torusSlope V₀ lam₀ (t, x)| := abs_add_le _ _
      _ < η_slope / 2 + η_slope / 2 := add_lt_add hstep1 hstep2
      _ = η_slope := add_halves _
  -- (3) By Grönwall (`dist_le_of_approx_trajectories_ODE`), `|Φ(s, x) - Φ₀(s, x)| < η_flow` for ALL `s ∈ [0, 1]` and ALL `x`!
  obtain ⟨hcdV, _, hper_xV, MV, KV, hMV_bdd, hKV_lip⟩ := torusSlope_props hV_pos hlam
  have hflow_close : ∀ (x : ℝ) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
      |odeFlow (torusSlope V lam) s x - odeFlow (torusSlope V₀ lam₀) s x| < η_flow := by
    intro x s hs
    have hV_spec := odeFlow_spec hcdV.continuous hMV_bdd hKV_lip x
    have h0_spec := odeFlow_spec hcd₀.continuous hM₀_bdd hK₀_lip x
    have hd := dist_le_of_approx_trajectories_ODE (v := fun t y => torusSlope V₀ lam₀ (t, y))
      (K := K₀) (εf := η_slope) (εg := 0) (δ := 0) (a := 0) (b := 1)
      hK₀_lip
      (fun t _ => (hV_spec.2 t).continuousAt.continuousWithinAt)
      (fun t _ => (hV_spec.2 t).hasDerivWithinAt)
      (fun t _ => le_of_lt (by simpa [Real.dist_eq] using hslope_close t (odeFlow (torusSlope V lam) t x)))
      (fun t _ => (h0_spec.2 t).continuousAt.continuousWithinAt)
      (fun t _ => (h0_spec.2 t).hasDerivWithinAt)
      (fun t _ => by simp)
      (by rw [hV_spec.1, h0_spec.1, dist_self])
      s hs
    rw [add_zero, Real.dist_eq] at hd
    have hgb : gronwallBound 0 K₀ η_slope (s - 0) ≤ η_slope * E₀ := by
      rw [sub_zero]
      by_cases hK0 : (K₀ : ℝ) = 0
      · rw [hK0, gronwallBound_K0]
        dsimp only
        rw [zero_add]
        have h1 : (1 : ℝ) ≤ E₀ := by dsimp only [E₀]; rw [hK0, Real.exp_zero]
        nlinarith [hs.2, hηslope_pos]
      · rw [gronwallBound_of_K_ne_0 hK0]
        dsimp only
        rw [zero_mul, zero_add]
        -- `(exp(K₀ s) - 1) / K₀ ≤ s * exp(K₀ s) ≤ E₀` (by MVT on `exp`!)
        have hexp_sub : Real.exp ((K₀ : ℝ) * s) - 1 ≤ (K₀ : ℝ) * s * Real.exp ((K₀ : ℝ) * s) := by
          have h := Real.add_one_le_exp (-(K₀ : ℝ) * s)
          have hm := mul_le_mul_of_nonneg_right h (Real.exp_pos ((K₀ : ℝ) * s)).le
          rw [add_mul, one_mul, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero] at hm
          nlinarith [Real.exp_pos ((K₀ : ℝ) * s)]
        have hK0_pos : 0 < (K₀ : ℝ) := lt_of_le_of_ne K₀.coe_nonneg (Ne.symm hK0)
        have hdiv : (Real.exp ((K₀ : ℝ) * s) - 1) / (K₀ : ℝ) ≤ s * Real.exp ((K₀ : ℝ) * s) := by
          rw [div_le_iff₀ hK0_pos]; linarith
        have hleE : s * Real.exp ((K₀ : ℝ) * s) ≤ E₀ := by
          have he : Real.exp ((K₀ : ℝ) * s) ≤ E₀ :=
            Real.exp_le_exp.mpr (by nlinarith [hs.2, K₀.coe_nonneg])
          nlinarith [hs.1, hs.2, Real.exp_pos ((K₀ : ℝ) * s)]
        have hmul := mul_le_mul_of_nonneg_left (le_trans hdiv hleE) (le_of_lt hηslope_pos)
        linarith [show η_slope / (K₀ : ℝ) * (Real.exp ((K₀ : ℝ) * s) - 1) =
            η_slope * ((Real.exp ((K₀ : ℝ) * s) - 1) / (K₀ : ℝ)) by ring]
    have hlt : η_slope * E₀ < η_flow := by
      have h1 : η_slope ≤ η_flow / (2 * E₀) := min_le_left _ _
      have := mul_le_mul_of_nonneg_right h1 (le_of_lt hE₀_pos)
      have heq : η_flow / (2 * E₀) * E₀ = η_flow / 2 := by field_simp [ne_of_gt hE₀_pos]
      linarith
    exact lt_of_le_of_lt (le_trans hd hgb) hlt
  -- (4) Uniform closeness of `sxV V lam (s, Φ(s, x))` to `sxV V₀ lam₀ (s, Φ₀(s, x))` (within `η_exp`),
  -- giving `|deriv (torusReturnLift V lam) x - deriv (torusReturnLift V₀ lam₀) x| < ε`!
  have hsx_close : ∀ (t x : ℝ), |sxV V lam t x - sxV V₀ lam t x| < η_exp / 4 := by
    intro t x
    obtain ⟨hdt, hdx, hdfd, hBvec, hBfd⟩ := hpt_bounds t x
    rw [hsxV_formula V hV_pos lam hlam t x, hsxV_formula V₀ hpos₀ lam hlam t x]
    set a1 := (fderivWithin ℝ V.vec torusFamilyDom (lam, t, x) (0, 0, 1)).2
    set a0 := (fderivWithin ℝ V₀.vec torusFamilyDom (lam, t, x) (0, 0, 1)).2
    set b1 := (fderivWithin ℝ V.vec torusFamilyDom (lam, t, x) (0, 0, 1)).1
    set b0 := (fderivWithin ℝ V₀.vec torusFamilyDom (lam, t, x) (0, 0, 1)).1
    set u1 := V.vt lam t x; set u0 := V₀.vt lam t x
    set v1 := V.vx lam t x; set v0 := V₀.vx lam t x
    have ha_diff : |a1 - a0| < r_ck := lt_of_le_of_lt
      (by simpa [Real.norm_eq_abs, a1, a0] using
        norm_snd_le (fderivWithin ℝ V.vec torusFamilyDom (lam, t, x) (0, 0, 1) -
          fderivWithin ℝ V₀.vec torusFamilyDom (lam, t, x) (0, 0, 1))) hdfd
    have hb_diff : |b1 - b0| < r_ck := lt_of_le_of_lt
      (by simpa [Real.norm_eq_abs, b1, b0] using
        norm_fst_le (fderivWithin ℝ V.vec torusFamilyDom (lam, t, x) (0, 0, 1) -
          fderivWithin ℝ V₀.vec torusFamilyDom (lam, t, x) (0, 0, 1))) hdfd
    have ha0_B : |a0| ≤ B₀ := le_trans (by simpa [Real.norm_eq_abs, a0] using norm_snd_le (fderivWithin ℝ V₀.vec torusFamilyDom (lam, t, x) (0, 0, 1))) hBfd
    have hb0_B : |b0| ≤ B₀ := le_trans (by simpa [Real.norm_eq_abs, b0] using norm_fst_le (fderivWithin ℝ V₀.vec torusFamilyDom (lam, t, x) (0, 0, 1))) hBfd
    have hu0_B : |u0| ≤ B₀ := le_trans (by simpa [Real.norm_eq_abs, u0, SmoothTorusFamily.vt] using norm_fst_le (V₀.vec (lam, t, x))) hBvec
    have hv0_B : |v0| ≤ B₀ := le_trans (by simpa [Real.norm_eq_abs, v0, SmoothTorusFamily.vx] using norm_snd_le (V₀.vec (lam, t, x))) hBvec
    have hu1_B : |u1| ≤ B₀ + 1 := by
      have : |u1| ≤ |u1 - u0| + |u0| := by simpa using abs_add_le (u1 - u0) u0
      linarith
    have hv1_B : |v1| ≤ B₀ + 1 := by
      have : |v1| ≤ |v1 - v0| + |v0| := by simpa using abs_add_le (v1 - v0) v0
      linarith
    have hu1_pos : m₀ / 2 < u1 := hV_vt_ge lam hlam t x
    have hu0_pos : m₀ ≤ u0 := hvt₀_ge lam hlam t x
    have hnum_diff : |(a1 * u1 - v1 * b1) - (a0 * u0 - v0 * b0)| ≤ 4 * (B₀ + 1) * r_ck := by
      have hrew : (a1 * u1 - v1 * b1) - (a0 * u0 - v0 * b0) =
          (a1 - a0) * u1 + a0 * (u1 - u0) - (v1 - v0) * b0 - v1 * (b1 - b0) := by ring
      rw [hrew]
      have h1 : |(a1 - a0) * u1| ≤ r_ck * (B₀ + 1) := by
        rw [abs_mul]; exact mul_le_mul (le_of_lt ha_diff) hu1_B (abs_nonneg _) (le_of_lt hr_pos)
      have h2 : |a0 * (u1 - u0)| ≤ B₀ * r_ck := by
        rw [abs_mul]; exact mul_le_mul ha0_B (le_of_lt hdt) (abs_nonneg _) (le_of_lt hB₀_pos)
      have h3 : |(v1 - v0) * b0| ≤ r_ck * B₀ := by
        rw [abs_mul]; exact mul_le_mul (le_of_lt hdx) hb0_B (abs_nonneg _) (le_of_lt hr_pos)
      have h4 : |v1 * (b1 - b0)| ≤ (B₀ + 1) * r_ck := by
        rw [abs_mul]; exact mul_le_mul hv1_B (le_of_lt hb_diff) (abs_nonneg _) (by positivity)
      have htri1 := abs_sub ((a1 - a0) * u1 + a0 * (u1 - u0) - (v1 - v0) * b0) (v1 * (b1 - b0))
      have htri2 := abs_sub ((a1 - a0) * u1 + a0 * (u1 - u0)) ((v1 - v0) * b0)
      have htri3 := abs_add_le ((a1 - a0) * u1) (a0 * (u1 - u0))
      linarith
    have hnum0_B : |a0 * u0 - v0 * b0| ≤ 2 * B₀ ^ 2 := by
      calc |a0 * u0 - v0 * b0| ≤ |a0 * u0| + |v0 * b0| := abs_sub _ _
        _ = |a0| * |u0| + |v0| * |b0| := by rw [abs_mul, abs_mul]
        _ ≤ B₀ * B₀ + B₀ * B₀ := add_le_add
            (mul_le_mul ha0_B hu0_B (abs_nonneg _) (le_of_lt hB₀_pos))
            (mul_le_mul hv0_B hb0_B (abs_nonneg _) (le_of_lt hB₀_pos))
        _ = 2 * B₀ ^ 2 := by ring
    have hden_diff : |u1 ^ 2 - u0 ^ 2| ≤ 2 * (B₀ + 1) * r_ck := by
      have hrew : u1 ^ 2 - u0 ^ 2 = (u1 - u0) * (u1 + u0) := by ring
      rw [hrew, abs_mul]
      have hsum : |u1 + u0| ≤ 2 * (B₀ + 1) := by
        calc |u1 + u0| ≤ |u1| + |u0| := abs_add_le _ _
          _ ≤ (B₀ + 1) + B₀ := add_le_add hu1_B hu0_B
          _ ≤ 2 * (B₀ + 1) := by linarith
      have := mul_le_mul (le_of_lt hdt) hsum (abs_nonneg _) (le_of_lt hr_pos)
      linarith
    have hrew_q : (a1 * u1 - v1 * b1) / u1 ^ 2 - (a0 * u0 - v0 * b0) / u0 ^ 2 =
        (((a1 * u1 - v1 * b1) - (a0 * u0 - v0 * b0)) * u0 ^ 2 -
         (a0 * u0 - v0 * b0) * (u1 ^ 2 - u0 ^ 2)) / (u1 ^ 2 * u0 ^ 2) := by
      field_simp [ne_of_gt (lt_trans (half_pos hm₀_pos) hu1_pos), ne_of_gt (lt_of_lt_of_le hm₀_pos hu0_pos)]; ring
    have hden_pos : 0 < u1 ^ 2 * u0 ^ 2 :=
      mul_pos (pow_pos (lt_trans (half_pos hm₀_pos) hu1_pos) 2) (pow_pos (lt_of_lt_of_le hm₀_pos hu0_pos) 2)
    rw [hrew_q, abs_div, abs_of_pos hden_pos]
    have htop_le : |((a1 * u1 - v1 * b1) - (a0 * u0 - v0 * b0)) * u0 ^ 2 -
        (a0 * u0 - v0 * b0) * (u1 ^ 2 - u0 ^ 2)| ≤ 8 * (B₀ + 1) ^ 3 * r_ck := by
      have hu0_sq : |u0 ^ 2| ≤ B₀ ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hu0_B 2
      have h1 : |((a1 * u1 - v1 * b1) - (a0 * u0 - v0 * b0)) * u0 ^ 2| ≤ 4 * (B₀ + 1) * B₀ ^ 2 * r_ck := by
        rw [abs_mul]
        have := mul_le_mul hnum_diff hu0_sq (abs_nonneg _) (by positivity)
        linarith
      have h2 : |(a0 * u0 - v0 * b0) * (u1 ^ 2 - u0 ^ 2)| ≤ 4 * B₀ ^ 2 * (B₀ + 1) * r_ck := by
        rw [abs_mul]
        have := mul_le_mul hnum0_B hden_diff (abs_nonneg _) (by positivity)
        linarith
      have htri := abs_sub (((a1 * u1 - v1 * b1) - (a0 * u0 - v0 * b0)) * u0 ^ 2)
        ((a0 * u0 - v0 * b0) * (u1 ^ 2 - u0 ^ 2))
      have hpoly : 4 * (B₀ + 1) * B₀ ^ 2 + 4 * B₀ ^ 2 * (B₀ + 1) ≤ 8 * (B₀ + 1) ^ 3 := by
        have hsq : B₀ ^ 2 ≤ (B₀ + 1) ^ 2 := by nlinarith [le_of_lt hB₀_pos]
        have := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ 8 * (B₀ + 1) by positivity)
        linarith [show 8 * (B₀ + 1) * (B₀ + 1) ^ 2 = 8 * (B₀ + 1) ^ 3 by ring,
          show 4 * (B₀ + 1) * B₀ ^ 2 + 4 * B₀ ^ 2 * (B₀ + 1) = 8 * (B₀ + 1) * B₀ ^ 2 by ring]
      have hpmul := mul_le_mul_of_nonneg_right hpoly (le_of_lt hr_pos)
      linarith
    have hden_ge : m₀ ^ 4 / 4 ≤ u1 ^ 2 * u0 ^ 2 := by
      have h1 : m₀ ^ 2 / 4 ≤ u1 ^ 2 := by
        have hu1_nn : 0 ≤ u1 := le_of_lt (lt_trans (half_pos hm₀_pos) hu1_pos)
        have := mul_le_mul (le_of_lt hu1_pos) (le_of_lt hu1_pos) (by positivity) hu1_nn
        linarith [show m₀ / 2 * (m₀ / 2) = m₀ ^ 2 / 4 by ring, show u1 * u1 = u1 ^ 2 by ring]
      have h2 : m₀ ^ 2 ≤ u0 ^ 2 := by
        have := mul_le_mul hu0_pos hu0_pos (le_of_lt hm₀_pos) (le_trans (le_of_lt hm₀_pos) hu0_pos)
        linarith [show m₀ * m₀ = m₀ ^ 2 by ring, show u0 * u0 = u0 ^ 2 by ring]
      have := mul_le_mul h1 h2 (by positivity) (by positivity)
      linarith [show m₀ ^ 2 / 4 * m₀ ^ 2 = m₀ ^ 4 / 4 by ring]
    have hdiv_le : 8 * (B₀ + 1) ^ 3 * r_ck / (u1 ^ 2 * u0 ^ 2) ≤ 32 * (B₀ + 1) ^ 3 / m₀ ^ 4 * r_ck := by
      rw [div_le_iff₀ hden_pos]
      have h1 : 32 * (B₀ + 1) ^ 3 / m₀ ^ 4 * (m₀ ^ 4 / 4) = 8 * (B₀ + 1) ^ 3 := by
        field_simp [ne_of_gt hm₀_pos]; ring
      have h2 : 8 * (B₀ + 1) ^ 3 ≤ 32 * (B₀ + 1) ^ 3 / m₀ ^ 4 * (u1 ^ 2 * u0 ^ 2) := by
        have := mul_le_mul_of_nonneg_left hden_ge (show (0 : ℝ) ≤ 32 * (B₀ + 1) ^ 3 / m₀ ^ 4 by positivity)
        linarith
      have h3 := mul_le_mul_of_nonneg_right h2 (le_of_lt hr_pos)
      linarith [show 32 * (B₀ + 1) ^ 3 / m₀ ^ 4 * (u1 ^ 2 * u0 ^ 2) * r_ck =
          32 * (B₀ + 1) ^ 3 / m₀ ^ 4 * r_ck * (u1 ^ 2 * u0 ^ 2) by ring]
    have hC_gt : 32 * (B₀ + 1) ^ 3 / m₀ ^ 4 < C_rat := by
      dsimp only [C_rat]
      have hnn : (0 : ℝ) ≤ 32 * (B₀ + 1) ^ 3 / m₀ ^ 4 := by positivity
      have h2x : 64 * (B₀ + 1) ^ 3 / m₀ ^ 4 = 2 * (32 * (B₀ + 1) ^ 3 / m₀ ^ 4) := by ring
      linarith
    have hr_le : r_ck ≤ η_exp / (4 * C_rat) :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    calc _ ≤ 8 * (B₀ + 1) ^ 3 * r_ck / (u1 ^ 2 * u0 ^ 2) := div_le_div_of_nonneg_right htop_le (le_of_lt hden_pos)
      _ ≤ 32 * (B₀ + 1) ^ 3 / m₀ ^ 4 * r_ck := hdiv_le
      _ < C_rat * r_ck := mul_lt_mul_of_pos_right hC_gt hr_pos
      _ ≤ C_rat * (η_exp / (4 * C_rat)) := mul_le_mul_of_nonneg_left hr_le (le_of_lt hCrat_pos)
      _ = η_exp / 4 := by field_simp [ne_of_gt hCrat_pos]
  -- Combine (1), (2), (3), (4):
  refine ⟨hV_pos, fun x => ?_, fun x => ?_⟩
  · rw [(torusReturnLift_spec hV_pos hlam).2.1 x, (torusReturnLift_spec hpos₀ hlam₀).2.1 x]
    exact lt_trans (hflow_close x 1 ⟨zero_le_one, le_rfl⟩)
      (lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _))
        (by
          have : 1 ≤ E₀ := Real.one_le_exp K₀.coe_nonneg
          have h1 : ε / (2 * E₀) ≤ ε / 2 := div_le_div_of_nonneg_left (le_of_lt hε) (by positivity) (by linarith)
          linarith))
  · -- Derivative comparison via `odeFlow_hasDerivAt_x`:
    have hV_eq : ⇑(torusReturnLift V lam) = fun y => odeFlow (torusSlope V lam) 1 y :=
      funext (torusReturnLift_spec hV_pos hlam).2.1
    have h0_eq : ⇑(torusReturnLift V₀ lam₀) = fun y => odeFlow (torusSlope V₀ lam₀) 1 y :=
      funext (torusReturnLift_spec hpos₀ hlam₀).2.1
    rw [hV_eq, h0_eq,
      (odeFlow_hasDerivAt_x (hcdV.of_le (by simp)) hMV_bdd hKV_lip 1 x).deriv,
      (odeFlow_hasDerivAt_x (hcd₀.of_le (by simp)) hM₀_bdd hK₀_lip 1 x).deriv]
    -- Show `|∫_0^1 sxV V lam s (Φ s x) - ∫_0^1 sxV V₀ lam₀ s (Φ₀ s x)| < η_exp`:
    set I1 := ∫ s in (0 : ℝ)..1, sxV V lam s (odeFlow (torusSlope V lam) s x)
    set I0 := ∫ s in (0 : ℝ)..1, sxV V₀ lam₀ s (odeFlow (torusSlope V₀ lam₀) s x)
    have hI_diff : |I1 - I0| < η_exp := by
      have hcont1 : ContinuousOn (fun s => sxV V lam s (odeFlow (torusSlope V lam) s x)) (Icc 0 1) := by
        have hflow_c : Continuous (fun s => odeFlow (torusSlope V lam) s x) :=
          continuous_iff_continuousAt.mpr fun s => (odeFlow_spec hcdV.continuous hMV_bdd hKV_lip x).2 s |>.continuousAt
        have hsx_c : Continuous (fun p : ℝ × ℝ => deriv (fun y => torusSlope V lam (p.1, y)) p.2) := by
          have heq : (fun p : ℝ × ℝ => deriv (fun y => torusSlope V lam (p.1, y)) p.2) =
              fun p => fderiv ℝ (torusSlope V lam) p (0, 1) := by
            funext ⟨s, y⟩
            have h1 := (hcdV.differentiable (by simp)).differentiableAt (x := (s, y)) |>.hasFDerivAt
            have h2 : HasDerivAt (fun u : ℝ => (s, u)) ((0 : ℝ), (1 : ℝ)) y :=
              (hasDerivAt_const y s).prodMk (hasDerivAt_id y)
            exact (h1.comp_hasDerivAt y h2).deriv
          rw [heq]; exact (hcdV.continuous_fderiv (by simp)).clm_apply continuous_const
        exact (hsx_c.comp (continuous_id.prodMk hflow_c)).continuousOn
      have hcont0 : ContinuousOn (fun s => sxV V₀ lam₀ s (odeFlow (torusSlope V₀ lam₀) s x)) (Icc 0 1) := by
        have hflow_c : Continuous (fun s => odeFlow (torusSlope V₀ lam₀) s x) :=
          continuous_iff_continuousAt.mpr fun s => (odeFlow_spec hcd₀.continuous hM₀_bdd hK₀_lip x).2 s |>.continuousAt
        have hsx_c : Continuous (fun p : ℝ × ℝ => deriv (fun y => torusSlope V₀ lam₀ (p.1, y)) p.2) := by
          have heq : (fun p : ℝ × ℝ => deriv (fun y => torusSlope V₀ lam₀ (p.1, y)) p.2) =
              fun p => fderiv ℝ (torusSlope V₀ lam₀) p (0, 1) := by
            funext ⟨s, y⟩
            have h1 := (hcd₀.differentiable (by simp)).differentiableAt (x := (s, y)) |>.hasFDerivAt
            have h2 : HasDerivAt (fun u : ℝ => (s, u)) ((0 : ℝ), (1 : ℝ)) y :=
              (hasDerivAt_const y s).prodMk (hasDerivAt_id y)
            exact (h1.comp_hasDerivAt y h2).deriv
          rw [heq]; exact (hcd₀.continuous_fderiv (by simp)).clm_apply continuous_const
        exact (hsx_c.comp (continuous_id.prodMk hflow_c)).continuousOn
      rw [← intervalIntegral.integral_sub
        (hcont1.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) zero_le_one)
        (hcont0.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) zero_le_one)]
      have hpt : ∀ s ∈ Icc (0 : ℝ) 1,
          |sxV V lam s (odeFlow (torusSlope V lam) s x) - sxV V₀ lam₀ s (odeFlow (torusSlope V₀ lam₀) s x)| ≤ η_exp / 2 := by
        intro s hs
        set y1 := odeFlow (torusSlope V lam) s x
        set y0 := odeFlow (torusSlope V₀ lam₀) s x
        have hp1 := hsx_close s y1
        have hp2 : |sxV V₀ lam s y1 - sxV V₀ lam₀ s y0| < η_exp / 4 := by
          have hsx_per_x : ∀ (l : ℝ) (hl : l ∈ Icc (0 : ℝ) 1) (n : ℤ) (y : ℝ),
              sxV V₀ l s (y + n) = sxV V₀ l s y := by
            intro l hl n y
            have hpx := (torusSlope_props hpos₀ hl).2.2.1
            have hstep : ∀ z, sxV V₀ l s (z + 1) = sxV V₀ l s z := fun z => by
              dsimp only [sxV]
              have h1 : (fun u => torusSlope V₀ l (s, u)) = fun u => torusSlope V₀ l (s, u + 1) :=
                funext fun u => (hpx s u).symm
              conv_rhs => rw [h1]
              exact (deriv_comp_add_const (fun u => torusSlope V₀ l (s, u)) 1 z).symm
            induction n using Int.induction_on with
            | zero => simp
            | succ n ih => rw [Int.cast_add, Int.cast_one, ← add_assoc, hstep, ih]
            | pred n ih =>
              have hs1 := hstep (y + (-(n : ℝ) - 1))
              have ha : y + (-(n : ℝ) - 1) + 1 = y + (↑(-(n : ℤ)) : ℝ) := by push_cast; ring
              have hb : y + (↑(-(n : ℤ) - 1) : ℝ) = y + (-(n : ℝ) - 1) := by push_cast; ring
              rw [hb, ← hs1, ha, ih]
          set k : ℤ := ⌊y0⌋
          set y0' := y0 - (k : ℝ)
          set y1' := y1 - (k : ℝ)
          have hy0_eq : sxV V₀ lam₀ s y0 = sxV V₀ lam₀ s y0' := by
            have : y0 = y0' + (k : ℝ) := by dsimp only [y0']; ring
            conv_lhs => rw [this]
            exact hsx_per_x lam₀ hlam₀ k y0'
          have hy1_eq : sxV V₀ lam s y1 = sxV V₀ lam s y1' := by
            have : y1 = y1' + (k : ℝ) := by dsimp only [y1']; ring
            conv_lhs => rw [this]
            exact hsx_per_x lam hlam k y1'
          rw [hy1_eq, hy0_eq]
          have hy0'_mem : y0' ∈ Icc (-1 : ℝ) 2 := by
            have h1 : 0 ≤ y0' := sub_nonneg.mpr (Int.floor_le y0)
            have h2 : y0' < 1 := by dsimp only [y0', k]; linarith [Int.lt_floor_add_one y0]
            constructor <;> linarith
          have hfl := hflow_close x s hs
          have hfl_half : |y1 - y0| < 1 / 2 := lt_of_lt_of_le hfl (min_le_right _ _)
          have hfl_sx : |y1 - y0| < δ_sx := lt_of_lt_of_le hfl
            (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (by linarith)))
          have hy1'_mem : y1' ∈ Icc (-1 : ℝ) 2 := by
            have h1 : 0 ≤ y0' := sub_nonneg.mpr (Int.floor_le y0)
            have h2 : y0' < 1 := by dsimp only [y0', k]; linarith [Int.lt_floor_add_one y0]
            have h3 : y1' - y0' = y1 - y0 := by dsimp only [y1', y0']; ring
            rw [abs_lt] at hfl_half; constructor <;> linarith
          have hd : dist (lam, s, y1') (lam₀, s, y0') < δ_sx := by
            change max (dist lam lam₀) (max (dist s s) (dist y1' y0')) < δ_sx
            rw [dist_self, max_eq_right dist_nonneg, max_lt_iff]
            refine ⟨?_, ?_⟩
            · simpa [Real.dist_eq] using lt_of_lt_of_le hlam_close
                (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
            · rw [Real.dist_eq, show y1' - y0' = y1 - y0 by dsimp only [y1', y0']; ring]
              exact hfl_sx
          simpa [Real.dist_eq] using hδ_sx_prop (lam, s, y1') ⟨hlam, hs, hy1'_mem⟩
            (lam₀, s, y0') ⟨hlam₀, hs, hy0'_mem⟩ hd
        have htri : |sxV V lam s y1 - sxV V₀ lam₀ s y0| < η_exp / 2 := by
          calc |sxV V lam s y1 - sxV V₀ lam₀ s y0|
              = |(sxV V lam s y1 - sxV V₀ lam s y1) + (sxV V₀ lam s y1 - sxV V₀ lam₀ s y0)| := by ring_nf
            _ ≤ |sxV V lam s y1 - sxV V₀ lam s y1| + |sxV V₀ lam s y1 - sxV V₀ lam₀ s y0| := abs_add_le _ _
            _ < η_exp / 4 + η_exp / 4 := add_lt_add hp1 hp2
            _ = η_exp / 2 := by ring
        exact le_of_lt htri
      have hbound : ‖∫ s in (0 : ℝ)..1,
            (sxV V lam s (odeFlow (torusSlope V lam) s x) - sxV V₀ lam₀ s (odeFlow (torusSlope V₀ lam₀) s x))‖ ≤
          (η_exp / 2) * |1 - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => by
          rw [uIoc_of_le zero_le_one] at hs
          simpa [Real.norm_eq_abs] using hpt s ⟨le_of_lt hs.1, hs.2⟩
      rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hbound
      linarith
    have hI0_le : I0 ≤ (K₀ : ℝ) := by
      have hbound : ∀ s ∈ Icc (0 : ℝ) 1, sxV V₀ lam₀ s (odeFlow (torusSlope V₀ lam₀) s x) ≤ (K₀ : ℝ) := by
        intro s _
        have hlip := hK₀_lip s
        have hnorm : ‖sxV V₀ lam₀ s (odeFlow (torusSlope V₀ lam₀) s x)‖ ≤ (K₀ : ℝ) :=
          norm_deriv_le_of_lipschitz hlip (x₀ := odeFlow (torusSlope V₀ lam₀) s x)
        exact le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hnorm)
      have hcont0 : ContinuousOn (fun s => sxV V₀ lam₀ s (odeFlow (torusSlope V₀ lam₀) s x)) (Icc 0 1) := by
        have hflow_c : Continuous (fun s => odeFlow (torusSlope V₀ lam₀) s x) :=
          continuous_iff_continuousAt.mpr fun s => (odeFlow_spec hcd₀.continuous hM₀_bdd hK₀_lip x).2 s |>.continuousAt
        have hsx_c : Continuous (fun p : ℝ × ℝ => deriv (fun y => torusSlope V₀ lam₀ (p.1, y)) p.2) := by
          have heq : (fun p : ℝ × ℝ => deriv (fun y => torusSlope V₀ lam₀ (p.1, y)) p.2) =
              fun p => fderiv ℝ (torusSlope V₀ lam₀) p (0, 1) := by
            funext ⟨s, y⟩
            have h1 := (hcd₀.differentiable (by simp)).differentiableAt (x := (s, y)) |>.hasFDerivAt
            have h2 : HasDerivAt (fun u : ℝ => (s, u)) ((0 : ℝ), (1 : ℝ)) y :=
              (hasDerivAt_const y s).prodMk (hasDerivAt_id y)
            exact (h1.comp_hasDerivAt y h2).deriv
          rw [heq]; exact (hcd₀.continuous_fderiv (by simp)).clm_apply continuous_const
        exact (hsx_c.comp (continuous_id.prodMk hflow_c)).continuousOn
      have hle := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
        (hcont0.intervalIntegrable_of_Icc zero_le_one) intervalIntegrable_const hbound
      simpa [intervalIntegral.integral_const] using hle
    have hI_max : max I1 I0 ≤ (K₀ : ℝ) + 1 := by
      have h1 : η_exp ≤ 1 / 2 := min_le_right _ _
      rw [abs_lt] at hI_diff
      exact max_le (by linarith) (by linarith)
    have hexp_lip : |Real.exp I1 - Real.exp I0| ≤ Real.exp ((K₀ : ℝ) + 1) * |I1 - I0| := by
      have hmvt : ‖Real.exp I1 - Real.exp I0‖ ≤ Real.exp ((K₀ : ℝ) + 1) * ‖I1 - I0‖ := by
        rcases le_total I0 I1 with hle | hle
        · exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt)
            (fun u hu => by
              rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos u)]
              exact Real.exp_le_exp.mpr (le_trans hu.2 (le_trans (le_max_left I1 I0) hI_max)))
            (convex_Icc I0 I1) (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle)
        · have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt)
            (fun u hu => by
              rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos u)]
              exact Real.exp_le_exp.mpr (le_trans hu.2 (le_trans (le_max_right I1 I0) hI_max)))
            (convex_Icc I1 I0) (right_mem_Icc.mpr hle) (left_mem_Icc.mpr hle)
          simpa [norm_sub_rev] using h
      simpa [Real.norm_eq_abs] using hmvt
    have hlt : Real.exp ((K₀ : ℝ) + 1) * η_exp < ε := by
      rw [Real.exp_add]
      have h1 : η_exp ≤ ε / (4 * E₀ * Real.exp 1) := min_le_left _ _
      have hpos : 0 < E₀ * Real.exp 1 := mul_pos hE₀_pos (Real.exp_pos 1)
      have := mul_le_mul_of_nonneg_left h1 (le_of_lt hpos)
      have heq : (E₀ * Real.exp 1) * (ε / (4 * E₀ * Real.exp 1)) = ε / 4 := by field_simp [ne_of_gt hpos]
      linarith
    have hmul_lt : Real.exp ((K₀ : ℝ) + 1) * |I1 - I0| < Real.exp ((K₀ : ℝ) + 1) * η_exp :=
      mul_lt_mul_of_pos_left hI_diff (Real.exp_pos _)
    exact lt_trans (lt_of_le_of_lt hexp_lip hmul_lt) hlt

/-- Joint continuity of `(V, lam) ↦ liftedRotNum V lam` at any `(V₀, lam₀)` with `V₀.HasPosT`
and `lam₀ ∈ [0, 1]`. -/
theorem liftedRotNum_continuous {V₀ : SmoothTorusFamily} (hpos₀ : V₀.HasPosT)
    {lam₀ : ℝ} (hlam₀ : lam₀ ∈ Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (V : SmoothTorusFamily) (lam : ℝ),
      dist V V₀ < δ → lam ∈ Icc (0 : ℝ) 1 → |lam - lam₀| < δ →
      V.HasPosT ∧ |liftedRotNum V lam - liftedRotNum V₀ lam₀| < ε := by
  have hcont₀ : Continuous (torusReturnLift V₀ lam₀) :=
    (torusReturnLift_spec hpos₀ hlam₀).2.2.1.1.continuous
  obtain ⟨δ₁, hδ₁, hrot⟩ := translationNumber_continuous_C0 hcont₀ hε
  obtain ⟨δ₂, hδ₂, hC1⟩ := torusReturnLift_C1_continuous hpos₀ hlam₀ hδ₁
  refine ⟨δ₂, hδ₂, fun V lam hdist hlam hlam_c => ?_⟩
  obtain ⟨hV_pos, hC0, _⟩ := hC1 V lam hdist hlam hlam_c
  have hcontV : Continuous (torusReturnLift V lam) :=
    (torusReturnLift_spec hV_pos hlam).2.2.1.1.continuous
  exact ⟨hV_pos, hrot (torusReturnLift V lam) hcontV hC0⟩

end SurfaceCycles