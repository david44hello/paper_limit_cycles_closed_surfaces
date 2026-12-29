-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SurfaceCycles.Defs
public import SurfaceCycles.Proofs.Sec4CirclePert
public import SurfaceCycles.Proofs.Sec4TorusODE
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Section 4 main theorem and corollary: residual arbitrarily fast growth for smooth torus families

This module proves, completely from Lean's three standard axioms (given `YoccozSmoothConjugacy`):
1. `UTorus.Nonempty`, `isOpen_UTorus`, and `BaireSpace UTorus`.
2. Openness of `U_hyp M_seq a b Q` (existence of `q > Q` and `lam ∈ (a, b)` with at least
   `M_seq q` attracting and `M_seq q` repelling hyperbolic periodic orbits of exact least
   section period `q`) via `torusReturnLift_C1_continuous` and IVT.
3. Density of `U_hyp M_seq a b Q` inside `V_var a b` via Yoccoz smooth conjugacy,
   Diophantine density (`exists_diophantine_in_Ioo`), reduced rational approximation
   (`exists_reduced_rat_close`), and a 2-step explicit `C^∞` bump perturbation in
   conjugacy coordinates `(t, u) = (t, h (Ψ t z))`.
4. Baire category intersection over rational subintervals `(a, b) ⊆ [0, 1]` and thresholds
   `Q : ℕ`, proving `theorem_sec4_torus_generic_growth_proof` and
   `corollary_sec4_no_residual_uniform_bound_proof`.
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff Classical

namespace SurfaceCycles

private lemma contDiff_iterate_self {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∀ k : ℕ, ContDiff ℝ ∞ (f^[k]) := by
  intro k
  induction k with
  | zero => exact contDiff_id
  | succ k ih => rw [Function.iterate_succ']; exact hf.comp ih

/-! ## 1. `UTorus` is nonempty, open, and a Baire space -/

theorem uTorus_nonempty : UTorus.Nonempty := by
  refine ⟨linearTorusFamily, linearTorusFamily_hasPosT,
    0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
  have h0 : torusReturnLift linearTorusFamily 0 = CircleDeg1Lift.translate (Multiplicative.ofAdd (0 : ℝ)) :=
    ((torusReturnLift_spec linearTorusFamily_hasPosT ⟨le_rfl, zero_le_one⟩).2.2.2 _
      (linearTorusFamily_returnLift ⟨le_rfl, zero_le_one⟩)).symm
  have h1 : torusReturnLift linearTorusFamily 1 = CircleDeg1Lift.translate (Multiplicative.ofAdd (1 : ℝ)) :=
    ((torusReturnLift_spec linearTorusFamily_hasPosT ⟨zero_le_one, le_rfl⟩).2.2.2 _
      (linearTorusFamily_returnLift ⟨zero_le_one, le_rfl⟩)).symm
  unfold liftedRotNum
  rw [h0, h1, CircleDeg1Lift.translationNumber_translate, CircleDeg1Lift.translationNumber_translate]
  norm_num

theorem isOpen_UTorus : IsOpen UTorus := by
  rw [Metric.isOpen_iff]
  rintro V₀ ⟨hpos₀, l₁, hl₁, l₂, hl₂, hne⟩
  set ε := |liftedRotNum V₀ l₁ - liftedRotNum V₀ l₂| / 3
  have hε : 0 < ε := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
  obtain ⟨δ₁, hδ₁, hrot₁⟩ := liftedRotNum_continuous hpos₀ hl₁ hε
  obtain ⟨δ₂, hδ₂, hrot₂⟩ := liftedRotNum_continuous hpos₀ hl₂ hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun V hV => ?_⟩
  have h1 := hrot₁ V l₁ (lt_of_lt_of_le (Metric.mem_ball.mp hV) (min_le_left _ _)) hl₁ (by simp [hδ₁])
  have h2 := hrot₂ V l₂ (lt_of_lt_of_le (Metric.mem_ball.mp hV) (min_le_right _ _)) hl₂ (by simp [hδ₂])
  refine ⟨h1.1, l₁, hl₁, l₂, hl₂, fun heq => ?_⟩
  have htri : |liftedRotNum V₀ l₁ - liftedRotNum V₀ l₂| ≤
      |liftedRotNum V l₁ - liftedRotNum V₀ l₁| + |liftedRotNum V l₂ - liftedRotNum V₀ l₂| := by
    have hrew : liftedRotNum V₀ l₁ - liftedRotNum V₀ l₂ =
        -(liftedRotNum V l₁ - liftedRotNum V₀ l₁) + (liftedRotNum V l₂ - liftedRotNum V₀ l₂) := by linarith
    rw [hrew]
    calc _ ≤ |-(liftedRotNum V l₁ - liftedRotNum V₀ l₁)| + |liftedRotNum V l₂ - liftedRotNum V₀ l₂| := abs_add_le _ _
      _ = _ := by rw [abs_neg]
  linarith [h1.2, h2.2, show |liftedRotNum V₀ l₁ - liftedRotNum V₀ l₂| = 3 * ε by dsimp only [ε]; ring]

noncomputable instance : BaireSpace UTorus :=
  isOpen_UTorus.baireSpace

/-! ## 2. Openness of `V_var` and `U_hyp` in `UTorus` -/

/-- Families in `UTorus` whose lifted rotation number varies on `(a, b)`. -/
def VVar (a b : ℝ) : Set UTorus :=
  {V : UTorus | ∃ l₁ ∈ Ioo a b, ∃ l₂ ∈ Ioo a b, liftedRotNum V.1 l₁ ≠ liftedRotNum V.1 l₂}

/-- Families in `UTorus` having, for some `q > Q` and `lam ∈ (a, b)`, at least `M_seq q`
attracting and `M_seq q` repelling hyperbolic periodic orbits of exact least section period `q`. -/
def UHyp (M_seq : ℕ → ℕ) (a b : ℝ) (Q : ℕ) : Set UTorus :=
  {V : UTorus | ∃ (q : ℕ) (lam : ℝ), Q < q ∧ lam ∈ Ioo a b ∧
    HasHyperbolicOrbitsOfPeriod V.1 lam q (M_seq q)}

lemma isOpen_VVar {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) : IsOpen (VVar a b) := by
  rw [Metric.isOpen_iff]
  rintro ⟨V₀, hV₀⟩ ⟨l₁, hl₁, l₂, hl₂, hne⟩
  have hl₁_Icc : l₁ ∈ Icc (0 : ℝ) 1 := ⟨le_trans ha (le_of_lt hl₁.1), le_trans (le_of_lt hl₁.2) hb⟩
  have hl₂_Icc : l₂ ∈ Icc (0 : ℝ) 1 := ⟨le_trans ha (le_of_lt hl₂.1), le_trans (le_of_lt hl₂.2) hb⟩
  set ε := |liftedRotNum V₀ l₁ - liftedRotNum V₀ l₂| / 3
  have hε : 0 < ε := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
  obtain ⟨δ₁, hδ₁, hrot₁⟩ := liftedRotNum_continuous hV₀.1 hl₁_Icc hε
  obtain ⟨δ₂, hδ₂, hrot₂⟩ := liftedRotNum_continuous hV₀.1 hl₂_Icc hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ⟨V, hV⟩ hdist => ?_⟩
  have hd : dist V V₀ < min δ₁ δ₂ := Metric.mem_ball.mp hdist
  have h1 := hrot₁ V l₁ (lt_of_lt_of_le hd (min_le_left _ _)) hl₁_Icc (by simp [hδ₁])
  have h2 := hrot₂ V l₂ (lt_of_lt_of_le hd (min_le_right _ _)) hl₂_Icc (by simp [hδ₂])
  refine ⟨l₁, hl₁, l₂, hl₂, fun heq => ?_⟩
  have hrew : liftedRotNum V₀ l₁ - liftedRotNum V₀ l₂ =
      -(liftedRotNum V l₁ - liftedRotNum V₀ l₁) + (liftedRotNum V l₂ - liftedRotNum V₀ l₂) := by linarith
  have htri : |liftedRotNum V₀ l₁ - liftedRotNum V₀ l₂| ≤
      |liftedRotNum V l₁ - liftedRotNum V₀ l₁| + |liftedRotNum V l₂ - liftedRotNum V₀ l₂| := by
    rw [hrew]; calc _ ≤ _ := abs_add_le _ _
      _ = _ := by rw [abs_neg]
  linarith [h1.2, h2.2, show |liftedRotNum V₀ l₁ - liftedRotNum V₀ l₂| = 3 * ε by dsimp only [ε]; ring]

/-- `C¹`-closeness of `P` to `P₀` implies `C¹`-closeness of iterates `P^[k]` to `P₀^[k]`. -/
lemma iterate_C1_close {P₀ : CircleDeg1Lift} (hP₀ : IsSmoothCircleDiffeoLift P₀) :
    ∀ (k : ℕ) (ε : ℝ), 0 < ε →
      ∃ δ > 0, ∀ P : CircleDeg1Lift, IsSmoothCircleDiffeoLift P →
        (∀ x, |P x - P₀ x| < δ) →
        (∀ x, |deriv P x - deriv P₀ x| < δ) →
        (∀ x, |P^[k] x - P₀^[k] x| < ε) ∧
        (∀ x, |deriv (P^[k]) x - deriv (P₀^[k]) x| < ε) := by
  -- Helper: `P₀` and `deriv P₀` are uniformly continuous and bounded on `ℝ` (by `1`-periodicity)!
  have hP₀_cont : Continuous P₀ := hP₀.1.continuous
  have hdP₀_cont : Continuous (deriv P₀) := (hP₀.1.continuous_deriv (by simp))
  have hdP₀_per : ∀ x, deriv P₀ (x + 1) = deriv P₀ x := fun x => by
    have h1 : (fun y => P₀ (y + 1)) = fun y => P₀ y + 1 := funext hP₀.2.1
    have h2 : deriv (fun y => P₀ (y + 1)) x = deriv P₀ (x + 1) := deriv_comp_add_const P₀ 1 x
    rw [h1, deriv_add_const] at h2
    exact h2.symm
  have hdP₀_bdd : ∃ B : ℝ, 0 < B ∧ ∀ x, |deriv P₀ x| ≤ B := by
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hdP₀_cont.continuousOn
    refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right B 1), fun x => ?_⟩
    have hper_int : ∀ n : ℤ, deriv P₀ (x + n) = deriv P₀ x := fun n => by
      induction n using Int.induction_on with
      | zero => simp
      | succ n ih => rw [Int.cast_add, Int.cast_one, ← add_assoc, hdP₀_per, ih]
      | pred n ih =>
        have hs := hdP₀_per (x + (-(n : ℝ) - 1))
        have ha : x + (-(n : ℝ) - 1) + 1 = x + (↑(-(n : ℤ)) : ℝ) := by push_cast; ring
        have hb : x + (↑(-(n : ℤ) - 1) : ℝ) = x + (-(n : ℝ) - 1) := by push_cast; ring
        rw [hb, ← hs, ha, ih]
    have hred : deriv P₀ x = deriv P₀ (Int.fract x) := by
      have : Int.fract x = x + ((-⌊x⌋ : ℤ) : ℝ) := by simp [Int.fract, sub_eq_add_neg]
      rw [this, hper_int]
    rw [hred]
    have hmem : Int.fract x ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg x, le_of_lt (Int.fract_lt_one x)⟩
    exact le_trans (by simpa [Real.norm_eq_abs] using hB _ hmem) (le_max_left B 1)
  obtain ⟨B, hB_pos, hB⟩ := hdP₀_bdd
  have hdP₀_uc : UniformContinuous (deriv P₀) := by
    rw [Metric.uniformContinuous_iff]
    intro r hr
    have huc2 := (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).uniformContinuousOn_of_continuous hdP₀_cont.continuousOn
    obtain ⟨δ, hδ, hδ_p⟩ := Metric.uniformContinuousOn_iff.mp huc2 r hr
    refine ⟨min δ (1 / 2), lt_min hδ (by norm_num), fun x y hxy => ?_⟩
    have hxy_half : |x - y| < 1 / 2 := by simpa [Real.dist_eq] using lt_of_lt_of_le hxy (min_le_right _ _)
    set k : ℤ := ⌊y⌋
    set x' := x - (k : ℝ); set y' := y - (k : ℝ)
    have hper_int : ∀ (z : ℝ) (n : ℤ), deriv P₀ (z + n) = deriv P₀ z := fun z n => by
      induction n using Int.induction_on with
      | zero => simp
      | succ n ih => rw [Int.cast_add, Int.cast_one, ← add_assoc, hdP₀_per, ih]
      | pred n ih =>
        have hs := hdP₀_per (z + (-(n : ℝ) - 1))
        have ha : z + (-(n : ℝ) - 1) + 1 = z + (↑(-(n : ℤ)) : ℝ) := by push_cast; ring
        have hb : z + (↑(-(n : ℤ) - 1) : ℝ) = z + (-(n : ℝ) - 1) := by push_cast; ring
        rw [hb, ← hs, ha, ih]
    have h1 : deriv P₀ x = deriv P₀ x' := by
      have : x = x' + (k : ℝ) := by dsimp only [x']; ring
      conv_lhs => rw [this]; exact hper_int x' k
    have h2 : deriv P₀ y = deriv P₀ y' := by
      have : y = y' + (k : ℝ) := by dsimp only [y']; ring
      conv_lhs => rw [this]; exact hper_int y' k
    rw [h1, h2]
    have hy0 : 0 ≤ y' := sub_nonneg.mpr (Int.floor_le y)
    have hy1 : y' < 1 := by dsimp only [y', k]; linarith [Int.lt_floor_add_one y]
    have hxy' : x' - y' = x - y := by dsimp only [x', y']; ring
    rw [abs_lt] at hxy_half
    exact hδ_p x' ⟨by linarith, by linarith⟩ y' ⟨by linarith, by linarith⟩
      (by rw [Real.dist_eq, hxy']; simpa [Real.dist_eq] using lt_of_lt_of_le hxy (min_le_left _ _))
  have hP₀_lip : ∀ x y : ℝ, |P₀ x - P₀ y| ≤ B * |x - y| := fun x y => by
    have hmvt : ‖P₀ x - P₀ y‖ ≤ B * ‖x - y‖ := by
      rcases le_total y x with hle | hle
      · exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun u _ => (hP₀.1.differentiable (by simp)).differentiableAt.hasDerivAt.hasDerivWithinAt)
          (fun u _ => by simpa [Real.norm_eq_abs] using hB u)
          (convex_Icc y x) (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle)
      · have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun u _ => (hP₀.1.differentiable (by simp)).differentiableAt.hasDerivAt.hasDerivWithinAt)
          (fun u _ => by simpa [Real.norm_eq_abs] using hB u)
          (convex_Icc x y) (right_mem_Icc.mpr hle) (left_mem_Icc.mpr hle)
        simpa [norm_sub_rev] using h
    simpa [Real.norm_eq_abs] using hmvt
  have hderiv_iter_bdd : ∀ (k : ℕ) (x : ℝ), |deriv (P₀^[k]) x| ≤ B ^ k := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      have hd1 : HasDerivAt P₀ (deriv P₀ (P₀^[k] x)) (P₀^[k] x) :=
        (hP₀.1.differentiable (by simp)).differentiableAt.hasDerivAt
      have hd2 : HasDerivAt (P₀^[k]) (deriv (P₀^[k]) x) x :=
        ((contDiff_iterate_self hP₀.1 k).differentiable (by simp)).differentiableAt.hasDerivAt
      have hcomp : deriv (P₀^[k + 1]) x = deriv P₀ (P₀^[k] x) * deriv (P₀^[k]) x := by
        rw [Function.iterate_succ']; exact (hd1.comp x hd2).deriv
      rw [hcomp, abs_mul, pow_succ']
      exact mul_le_mul (hB _) (ih x) (abs_nonneg _) (le_of_lt hB_pos)
  intro k
  induction k with
  | zero =>
    intro ε hε
    exact ⟨1, zero_lt_one, fun P _ _ _ => ⟨fun x => by simpa using hε, fun x => by simpa using hε⟩⟩
  | succ k ih =>
    intro ε hε
    have hBk_pos : 0 < B ^ k := pow_pos hB_pos k
    set η_d := ε / (3 * (B ^ k + 1))
    obtain ⟨δ_uc, hδ_uc, hδ_uc_p⟩ := Metric.uniformContinuous_iff.mp hdP₀_uc η_d (by positivity)
    set ε_prev := min (min (ε / (2 * B)) δ_uc) (ε / (3 * (B + 1)))
    have hεp_pos : 0 < ε_prev := lt_min (lt_min (by positivity) hδ_uc) (by positivity)
    obtain ⟨δ_ih, hδ_ih, hih⟩ := ih ε_prev hεp_pos
    set δ := min δ_ih (min (ε / 2) (min (1 : ℝ) η_d))
    have hδ_pos : 0 < δ := lt_min hδ_ih (lt_min (half_pos hε) (lt_min zero_lt_one (by positivity)))
    refine ⟨δ, hδ_pos, fun P hP hC0 hC1 => ?_⟩
    obtain ⟨hC0_k, hC1_k⟩ := hih P hP
      (fun x => lt_of_lt_of_le (hC0 x) (min_le_left _ _))
      (fun x => lt_of_lt_of_le (hC1 x) (min_le_left _ _))
    constructor
    · intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have h1 : |P (P^[k] x) - P₀ (P^[k] x)| < ε / 2 :=
        lt_of_lt_of_le (hC0 _) (le_trans (min_le_right _ _) (min_le_left _ _))
      have h2 : |P₀ (P^[k] x) - P₀ (P₀^[k] x)| < ε / 2 := by
        have hlt := lt_of_lt_of_le (hC0_k x) (le_trans (min_le_left _ _) (min_le_left _ _))
        have hlip := hP₀_lip (P^[k] x) (P₀^[k] x)
        have hmul := mul_lt_mul_of_pos_left hlt hB_pos
        have heq : B * (ε / (2 * B)) = ε / 2 := by field_simp [ne_of_gt hB_pos]
        linarith
      calc |P (P^[k] x) - P₀ (P₀^[k] x)|
          = |(P (P^[k] x) - P₀ (P^[k] x)) + (P₀ (P^[k] x) - P₀ (P₀^[k] x))| := by ring_nf
        _ ≤ |P (P^[k] x) - P₀ (P^[k] x)| + |P₀ (P^[k] x) - P₀ (P₀^[k] x)| := abs_add_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add h1 h2
        _ = ε := add_halves ε
    · intro x
      have hdP : deriv (P^[k + 1]) x = deriv P (P^[k] x) * deriv (P^[k]) x := by
        rw [Function.iterate_succ']
        have h1 : HasDerivAt P (deriv P (P^[k] x)) (P^[k] x) :=
          (hP.1.differentiable (by simp)).differentiableAt.hasDerivAt
        have h2 : HasDerivAt (P^[k]) (deriv (P^[k]) x) x :=
          ((contDiff_iterate_self hP.1 k).differentiable (by simp)).differentiableAt.hasDerivAt
        exact (h1.comp x h2).deriv
      have hdP0 : deriv (P₀^[k + 1]) x = deriv P₀ (P₀^[k] x) * deriv (P₀^[k]) x := by
        rw [Function.iterate_succ']
        have h1 : HasDerivAt P₀ (deriv P₀ (P₀^[k] x)) (P₀^[k] x) :=
          (hP₀.1.differentiable (by simp)).differentiableAt.hasDerivAt
        have h2 : HasDerivAt (P₀^[k]) (deriv (P₀^[k]) x) x :=
          ((contDiff_iterate_self hP₀.1 k).differentiable (by simp)).differentiableAt.hasDerivAt
        exact (h1.comp x h2).deriv
      rw [hdP, hdP0]
      have hrew : deriv P (P^[k] x) * deriv (P^[k]) x - deriv P₀ (P₀^[k] x) * deriv (P₀^[k]) x =
          (deriv P (P^[k] x) - deriv P₀ (P^[k] x)) * deriv (P₀^[k]) x +
          (deriv P₀ (P^[k] x) - deriv P₀ (P₀^[k] x)) * deriv (P₀^[k]) x +
          deriv P (P^[k] x) * (deriv (P^[k]) x - deriv (P₀^[k]) x) := by ring
      rw [hrew]
      have h1a : |deriv P (P^[k] x) - deriv P₀ (P^[k] x)| < η_d :=
        lt_of_lt_of_le (hC1 _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
      have h1b : |deriv P₀ (P^[k] x) - deriv P₀ (P₀^[k] x)| < η_d := by
        have hk_uc : dist (P^[k] x) (P₀^[k] x) < δ_uc := by
          rw [Real.dist_eq]
          exact lt_of_lt_of_le (hC0_k x) (le_trans (min_le_left _ _) (min_le_right _ _))
        simpa [Real.dist_eq] using hδ_uc_p hk_uc
      have hdPk_le : |deriv P (P^[k] x)| ≤ B + 1 := by
        have h1 := lt_of_lt_of_le (hC1 (P^[k] x))
          (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
        have h2 := hB (P^[k] x)
        have : |deriv P (P^[k] x)| ≤ |deriv P (P^[k] x) - deriv P₀ (P^[k] x)| + |deriv P₀ (P^[k] x)| := by
          simpa using abs_add_le (deriv P (P^[k] x) - deriv P₀ (P^[k] x)) (deriv P₀ (P^[k] x))
        linarith
      have ht1 : |(deriv P (P^[k] x) - deriv P₀ (P^[k] x)) * deriv (P₀^[k]) x| < ε / 3 := by
        rw [abs_mul]
        have hle := mul_le_mul_of_nonneg_left (hderiv_iter_bdd k x) (abs_nonneg (deriv P (P^[k] x) - deriv P₀ (P^[k] x)))
        have hlt : η_d * B ^ k < ε / 3 := by
          dsimp only [η_d]; rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        nlinarith [hBk_pos]
      have ht2 : |(deriv P₀ (P^[k] x) - deriv P₀ (P₀^[k] x)) * deriv (P₀^[k]) x| < ε / 3 := by
        rw [abs_mul]
        have hle := mul_le_mul_of_nonneg_left (hderiv_iter_bdd k x) (abs_nonneg (deriv P₀ (P^[k] x) - deriv P₀ (P₀^[k] x)))
        have hlt : η_d * B ^ k < ε / 3 := by
          dsimp only [η_d]; rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        nlinarith [hBk_pos]
      have ht3 : |deriv P (P^[k] x) * (deriv (P^[k]) x - deriv (P₀^[k]) x)| < ε / 3 := by
        rw [abs_mul]
        have hlt := lt_of_lt_of_le (hC1_k x) (min_le_right _ _)
        have hmul : (B + 1) * |deriv (P^[k]) x - deriv (P₀^[k]) x| < ε / 3 := by
          have := mul_lt_mul_of_pos_left hlt (show (0 : ℝ) < B + 1 by positivity)
          have heq : (B + 1) * (ε / (3 * (B + 1))) = ε / 3 := by field_simp [ne_of_gt (show (0 : ℝ) < B + 1 by positivity)]
          linarith
        nlinarith [abs_nonneg (deriv (P^[k]) x - deriv (P₀^[k]) x)]
      have htri1 := abs_add_le ((deriv P (P^[k] x) - deriv P₀ (P^[k] x)) * deriv (P₀^[k]) x +
          (deriv P₀ (P^[k] x) - deriv P₀ (P₀^[k] x)) * deriv (P₀^[k]) x)
          (deriv P (P^[k] x) * (deriv (P^[k]) x - deriv (P₀^[k]) x))
      have htri2 := abs_add_le ((deriv P (P^[k] x) - deriv P₀ (P^[k] x)) * deriv (P₀^[k]) x)
          ((deriv P₀ (P^[k] x) - deriv P₀ (P₀^[k] x)) * deriv (P₀^[k]) x)
      linarith

/-- Openness of `UHyp M_seq a b Q` in `UTorus` by persistence of hyperbolic periodic orbits. -/
lemma isOpen_UHyp (M_seq : ℕ → ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (Q : ℕ) :
    IsOpen (UHyp M_seq a b Q) := by
  rw [Metric.isOpen_iff]
  rintro ⟨V₀, hV₀⟩ ⟨q, lam₀, hQq, hlam₀_Ioo, P₀, hP₀_ret, ⟨attr₀, ha_per, ha_hyp, ha_disj⟩,
    ⟨repel₀, hr_per, hr_hyp, hr_disj⟩⟩
  have hlam₀_Icc : lam₀ ∈ Icc (0 : ℝ) 1 := ⟨le_trans ha (le_of_lt hlam₀_Ioo.1), le_trans (le_of_lt hlam₀_Ioo.2) hb⟩
  have hP₀_eq : P₀ = torusReturnLift V₀ lam₀ :=
    (torusReturnLift_spec hV₀.1 hlam₀_Icc).2.2.2 P₀ hP₀_ret
  subst hP₀_eq
  have hP₀_sm : IsSmoothCircleDiffeoLift (torusReturnLift V₀ lam₀) := (torusReturnLift_spec hV₀.1 hlam₀_Icc).2.2.1
  have hq_pos : 0 < q := by omega
  -- Helper: persistence of a single finite family of hyperbolic periodic orbits of exact least period `q`!
  -- Package both `attr₀` and `repel₀` into one persistence lemma for `pts : Fin (M_seq q) → ℝ`:
  have hpersist : ∀ (pts : Fin (M_seq q) → ℝ) (sign_lt1 : Bool),
      (∀ i, HasLeastSectionPeriod (torusReturnLift V₀ lam₀) q (pts i)) →
      (∀ i, if sign_lt1 then (0 < deriv ((torusReturnLift V₀ lam₀)^[q]) (pts i) ∧ deriv ((torusReturnLift V₀ lam₀)^[q]) (pts i) < 1)
            else (1 < deriv ((torusReturnLift V₀ lam₀)^[q]) (pts i))) →
      (∀ i j, i ≠ j → ¬ SameCircleOrbit (torusReturnLift V₀ lam₀) (pts i) (pts j)) →
      ∃ ε > 0, ∀ P : CircleDeg1Lift, IsSmoothCircleDiffeoLift P →
        (∀ k ≤ q, ∀ x, |P^[k] x - (torusReturnLift V₀ lam₀)^[k] x| < ε) →
        (∀ x, |deriv (P^[q]) x - deriv ((torusReturnLift V₀ lam₀)^[q]) x| < ε) →
        ∃ pts' : Fin (M_seq q) → ℝ,
          (∀ i, HasLeastSectionPeriod P q (pts' i)) ∧
          (∀ i, if sign_lt1 then (0 < deriv (P^[q]) (pts' i) ∧ deriv (P^[q]) (pts' i) < 1)
                else (1 < deriv (P^[q]) (pts' i))) ∧
          (∀ i j, i ≠ j → ¬ SameCircleOrbit P (pts' i) (pts' j)) := by
    intro pts sign_lt1 hper hhyp hdisj
    let P₀ := torusReturnLift V₀ lam₀
    let M := M_seq q
    -- For each `i : Fin M`, extract integer `m i` with `P₀^[q] (pts i) = pts i + m i`:
    choose ms hms using fun i : Fin M => (hper i).2.1
    -- For each `i`, find small `r_i > 0` so `g_i(x) = P₀^[q] x - x - m i` has opposite signs at
    -- `pts i - r_i` and `pts i + r_i`, AND `deriv (P₀^[q])` stays bounded away from `0` and `1` on `[pts i - r_i, pts i + r_i]`:
    have hloc_i : ∀ i : Fin M, ∃ r > 0, ∃ η > 0,
        (∀ x ∈ Icc (pts i - r) (pts i + r),
          if sign_lt1 then (η ≤ deriv (P₀^[q]) x ∧ deriv (P₀^[q]) x ≤ 1 - η)
          else (1 + η ≤ deriv (P₀^[q]) x)) ∧
        ((P₀^[q] (pts i - r) - (pts i - r) - (ms i : ℝ)) *
         (P₀^[q] (pts i + r) - (pts i + r) - (ms i : ℝ)) < 0) ∧
        η ≤ |P₀^[q] (pts i - r) - (pts i - r) - (ms i : ℝ)| ∧
        η ≤ |P₀^[q] (pts i + r) - (pts i + r) - (ms i : ℝ)| := by
      intro i
      have hdq_cont : Continuous (deriv (P₀^[q])) := (contDiff_iterate_self hP₀_sm.1 q).continuous_deriv (by simp)
      set d0 := deriv (P₀^[q]) (pts i)
      have hmargin : ∃ η₁ > 0, ∀ x, |x - pts i| < η₁ →
          if sign_lt1 then (η₁ ≤ deriv (P₀^[q]) x ∧ deriv (P₀^[q]) x ≤ 1 - η₁)
          else (1 + η₁ ≤ deriv (P₀^[q]) x) := by
        cases sign_lt1 with
        | true =>
          have ⟨hd_pos, hd_lt1⟩ := hhyp i
          set m := min (d0 / 2) ((1 - d0) / 2)
          have hm : 0 < m := lt_min (half_pos hd_pos) (half_pos (sub_pos.mpr hd_lt1))
          obtain ⟨δ₁, hδ₁, hδ₁_p⟩ := Metric.continuousAt_iff.mp (hdq_cont.continuousAt (x := pts i)) (m / 2) (half_pos hm)
          refine ⟨min δ₁ (m / 2), lt_min hδ₁ (half_pos hm), fun x hx => ?_⟩
          have hcl := hδ₁_p (by simpa [Real.dist_eq] using lt_of_lt_of_le hx (min_le_left _ _))
          rw [Real.dist_eq, abs_lt] at hcl
          have hm1 : m ≤ d0 / 2 := min_le_left _ _
          have hm2 : m ≤ (1 - d0) / 2 := min_le_right _ _
          have hmin_r : min δ₁ (m / 2) ≤ m / 2 := min_le_right _ _
          simp only [↓reduceIte]; constructor <;> linarith
        | false =>
          have hd_gt1 : 1 < d0 := hhyp i
          set m := (d0 - 1) / 2
          have hm : 0 < m := half_pos (sub_pos.mpr hd_gt1)
          obtain ⟨δ₁, hδ₁, hδ₁_p⟩ := Metric.continuousAt_iff.mp (hdq_cont.continuousAt (x := pts i)) (m / 2) (half_pos hm)
          refine ⟨min δ₁ (m / 2), lt_min hδ₁ (half_pos hm), fun x hx => ?_⟩
          have hcl := hδ₁_p (by simpa [Real.dist_eq] using lt_of_lt_of_le hx (min_le_left _ _))
          rw [Real.dist_eq, abs_lt] at hcl
          have hmin_r : min δ₁ (m / 2) ≤ m / 2 := min_le_right _ _
          have hm_eq : d0 - 1 = 2 * m := by dsimp only [m]; ring
          simp only [Bool.false_eq_true, ↓reduceIte]; linarith
      obtain ⟨η₁, hη₁, hη₁_p⟩ := hmargin
      -- On `[pts i - η₁ / 2, pts i + η₁ / 2]`, `g(x) = P₀^[q] x - x - ms i` has derivative
      -- strictly negative (if `sign_lt1`) or strictly positive (if `!sign_lt1`)!
      set r := η₁ / 2
      have hr : 0 < r := half_pos hη₁
      have hr_eq : 2 * r = η₁ := by dsimp only [r]; ring
      let g : ℝ → ℝ := fun x => P₀^[q] x - x - (ms i : ℝ)
      have hg0 : g (pts i) = 0 := by dsimp only [g]; linarith [hms i]
      have hg_d : ∀ x, HasDerivAt g (deriv (P₀^[q]) x - 1) x := fun x =>
        (((contDiff_iterate_self hP₀_sm.1 q).differentiable (by simp)).differentiableAt.hasDerivAt.sub (hasDerivAt_id x)).sub_const _
      have hg_signs : g (pts i - r) * g (pts i + r) < 0 := by
        cases sign_lt1 with
        | true =>
          have hanti : StrictAntiOn g (Icc (pts i - r) (pts i + r)) := by
            refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
              (fun x _ => (hg_d x).continuousAt.continuousWithinAt) (fun x hx => ?_)
            rw [(hg_d x).deriv]
            have hx_cl : |x - pts i| < η₁ := by
              rw [interior_Icc] at hx; rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]
            have h1 := hη₁_p x hx_cl; simp only [↓reduceIte] at h1; linarith
          have hpos : 0 < g (pts i - r) := by
            rw [← hg0]; exact hanti ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
          have hneg : g (pts i + r) < 0 := by
            rw [← hg0]; exact hanti ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
          exact mul_neg_of_pos_of_neg hpos hneg
        | false =>
          have hmono : StrictMonoOn g (Icc (pts i - r) (pts i + r)) := by
            refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
              (fun x _ => (hg_d x).continuousAt.continuousWithinAt) (fun x hx => ?_)
            rw [(hg_d x).deriv]
            have hx_cl : |x - pts i| < η₁ := by
              rw [interior_Icc] at hx; rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]
            have h1 := hη₁_p x hx_cl; simp only [Bool.false_eq_true, ↓reduceIte] at h1; linarith
          have hneg : g (pts i - r) < 0 := by
            rw [← hg0]; exact hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
          have hpos : 0 < g (pts i + r) := by
            rw [← hg0]; exact hmono ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
          exact mul_neg_of_neg_of_pos hneg hpos
      have hne_l : g (pts i - r) ≠ 0 := fun h => by rw [h, zero_mul] at hg_signs; exact lt_irrefl _ hg_signs
      have hne_r : g (pts i + r) ≠ 0 := fun h => by rw [h, mul_zero] at hg_signs; exact lt_irrefl _ hg_signs
      set η := min η₁ (min |g (pts i - r)| |g (pts i + r)|)
      have hη : 0 < η := lt_min hη₁ (lt_min (abs_pos.mpr hne_l) (abs_pos.mpr hne_r))
      refine ⟨r, hr, η, hη, fun x hx => ?_, hg_signs,
        le_trans (min_le_right _ _) (min_le_left _ _),
        le_trans (min_le_right _ _) (min_le_right _ _)⟩
      have hx_cl : |x - pts i| < η₁ := by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]
      have h1 := hη₁_p x hx_cl
      have hη_le : η ≤ η₁ := min_le_left _ _
      cases sign_lt1 with
      | true => simp only [↓reduceIte] at h1 ⊢; constructor <;> linarith [h1.1, h1.2]
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at h1 ⊢; linarith
    -- Helper: distance from any real `z ∉ ℤ` to `ℤ` is strictly positive (`|z - round z| > 0`)!
    have hdist_int_pos : ∀ z : ℝ, (∀ m : ℤ, z ≠ m) → ∃ d > 0, ∀ m : ℤ, d ≤ |z - (m : ℝ)| := by
      intro z hz
      set d := min (z - (⌊z⌋ : ℝ)) ((⌊z⌋ : ℝ) + 1 - z)
      have h1 : 0 < z - (⌊z⌋ : ℝ) :=
        sub_pos.mpr (lt_of_le_of_ne (Int.floor_le z) (fun h => hz ⌊z⌋ h.symm))
      have h2 : 0 < (⌊z⌋ : ℝ) + 1 - z := sub_pos.mpr (Int.lt_floor_add_one z)
      refine ⟨d, lt_min h1 h2, fun m => ?_⟩
      rcases le_or_gt m ⌊z⌋ with hm | hm
      · have hmR : (m : ℝ) ≤ (⌊z⌋ : ℝ) := by exact_mod_cast hm
        have hpos : 0 ≤ z - (m : ℝ) := by linarith
        rw [abs_of_nonneg hpos]; linarith [min_le_left (z - (⌊z⌋ : ℝ)) ((⌊z⌋ : ℝ) + 1 - z)]
      · have hm1 : ⌊z⌋ + 1 ≤ m := Int.add_one_le_iff.mpr hm
        have hmR : (⌊z⌋ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm1
        have hneg : z - (m : ℝ) ≤ 0 := by linarith
        rw [abs_of_nonpos hneg]; linarith [min_le_right (z - (⌊z⌋ : ℝ)) ((⌊z⌋ : ℝ) + 1 - z)]
    -- Shrink `r_i` further so that:
    -- (a) for all `0 < j < q` and `x ∈ [pts i - r, pts i + r]`, `|P₀^[j] x - x - m| ≥ d_per > 0`,
    -- (b) for all `i ≠ i'`, `0 ≤ j < q`, `x ∈ [pts i - r, pts i + r]`, `x' ∈ [pts i' - r, pts i' + r]`,
    --     `|P₀^[j] x - x' - m| ≥ d_orb > 0`!
    -- Choose positive radius `r_0` uniformly over all `i : Fin M`, `0 ≤ j < q`:
    have hsep_per : ∀ (i : Fin M) (j : ℕ), 0 < j → j < q →
        ∃ d > 0, ∃ ρ > 0, ∀ x, |x - pts i| ≤ ρ → ∀ m : ℤ, d ≤ |P₀^[j] x - x - (m : ℝ)| := by
      intro i j hj0 hjq
      obtain ⟨d₀, hd₀, hd₀_p⟩ := hdist_int_pos (P₀^[j] (pts i) - pts i)
        (fun m hm => (hper i).2.2 j hj0 hjq m (by linarith))
      have hcont : Continuous (fun x => P₀^[j] x - x) := (contDiff_iterate_self hP₀_sm.1 j).continuous.sub continuous_id
      obtain ⟨ρ, hρ, hρ_p⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := pts i)) (d₀ / 2) (half_pos hd₀)
      refine ⟨d₀ / 2, half_pos hd₀, ρ / 2, half_pos hρ, fun x hx m => ?_⟩
      have hcl := hρ_p (by rw [Real.dist_eq]; linarith)
      rw [Real.dist_eq] at hcl
      have hm0 := hd₀_p m
      have htri : |P₀^[j] (pts i) - pts i - (m : ℝ)| ≤
          |(P₀^[j] x - x) - (P₀^[j] (pts i) - pts i)| + |P₀^[j] x - x - (m : ℝ)| := by
        have hrew : P₀^[j] (pts i) - pts i - (m : ℝ) =
            -((P₀^[j] x - x) - (P₀^[j] (pts i) - pts i)) + (P₀^[j] x - x - (m : ℝ)) := by ring
        rw [hrew]; calc _ ≤ _ := abs_add_le _ _
          _ = _ := by rw [abs_neg]
      linarith
    have hsep_orb : ∀ (i₁ i₂ : Fin M) (j : ℕ), i₁ ≠ i₂ → j < q →
        ∃ d > 0, ∃ ρ > 0, ∀ x₁ x₂, |x₁ - pts i₁| ≤ ρ → |x₂ - pts i₂| ≤ ρ →
          ∀ m : ℤ, d ≤ |P₀^[j] x₁ - x₂ - (m : ℝ)| := by
      intro i₁ i₂ j hne _
      obtain ⟨d₀, hd₀, hd₀_p⟩ := hdist_int_pos (P₀^[j] (pts i₁) - pts i₂)
        (fun m hm => hdisj i₁ i₂ hne ⟨j, m, by linarith⟩)
      have hcont : Continuous (fun x => P₀^[j] x) := (contDiff_iterate_self hP₀_sm.1 j).continuous
      obtain ⟨ρ₁, hρ₁, hρ₁_p⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := pts i₁)) (d₀ / 4) (by positivity)
      set ρ := min (ρ₁ / 2) (d₀ / 4)
      refine ⟨d₀ / 2, half_pos hd₀, ρ, lt_min (half_pos hρ₁) (by positivity), fun x₁ x₂ hx₁ hx₂ m => ?_⟩
      have hcl1 := hρ₁_p (by rw [Real.dist_eq]; linarith [min_le_left (ρ₁ / 2) (d₀ / 4)])
      rw [Real.dist_eq] at hcl1
      have hcl2 : |x₂ - pts i₂| ≤ d₀ / 4 := le_trans hx₂ (min_le_right _ _)
      have hm0 := hd₀_p m
      have hrew : P₀^[j] (pts i₁) - pts i₂ - (m : ℝ) =
          -(P₀^[j] x₁ - P₀^[j] (pts i₁)) + (x₂ - pts i₂) + (P₀^[j] x₁ - x₂ - (m : ℝ)) := by ring
      have htri1 := abs_add_le (-(P₀^[j] x₁ - P₀^[j] (pts i₁)) + (x₂ - pts i₂)) (P₀^[j] x₁ - x₂ - (m : ℝ))
      have htri2 := abs_add_le (-(P₀^[j] x₁ - P₀^[j] (pts i₁))) (x₂ - pts i₂)
      rw [← hrew] at htri1; rw [abs_neg] at htri2
      linarith
    -- Now combine finitely many positive radii/margins over `i : Fin M` and `j : Fin q`!
    by_cases hM0 : M_seq q = 0
    · refine ⟨1, zero_lt_one, fun P _ _ _ => ⟨fun i => False.elim (by have := i.2; omega),
        fun i => False.elim (by have := i.2; omega),
        fun i => False.elim (by have := i.2; omega),
        fun i => False.elim (by have := i.2; omega)⟩⟩
    have hM_ne : (Finset.univ : Finset (Fin M)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hM0⟩, Finset.mem_univ _⟩
    -- Even cleaner: for each `i`, first shrink `r_i` below ALL `ρ` from `hsep_per` and `hsep_orb`!
    -- Wait: `hloc_i` ALREADY gave a fixed `r_i`, OR we can get a single `ρ_max > 0` FIRST, then
    -- choose `r_i ≤ ρ_max` inside `hloc_i`! Let's just take `r_i = min (η₁ / 2) ρ_max`!
    -- Let's extract `ρ_per`, `d_per`, `ρ_orb`, `d_orb` first:
    have hfin_per : ∃ d_per > 0, ∃ ρ_per > 0, ∀ (i : Fin M) (j : ℕ), 0 < j → j < q →
        ∀ x, |x - pts i| ≤ ρ_per → ∀ m : ℤ, d_per ≤ |P₀^[j] x - x - (m : ℝ)| := by
      let S : Finset (Fin M × Fin q) := Finset.univ.filter (fun p => 0 < p.2.1)
      by_cases hS : S.Nonempty
      · choose df hdf ρf hρf hpf using fun p : {p : Fin M × Fin q // 0 < p.2.1} =>
          hsep_per p.1.1 p.1.2.1 p.2 p.1.2.2
        let S' : Finset {p : Fin M × Fin q // 0 < p.2.1} := Finset.univ
        have hS' : S'.Nonempty := by
          rcases hS with ⟨p, hp⟩
          exact ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _⟩
        refine ⟨S'.inf' hS' df, (Finset.lt_inf'_iff hS').mpr fun p _ => hdf p,
          S'.inf' hS' ρf, (Finset.lt_inf'_iff hS').mpr fun p _ => hρf p,
          fun i j hj0 hjq x hx m => ?_⟩
        let p : {p : Fin M × Fin q // 0 < p.2.1} := ⟨(i, ⟨j, hjq⟩), hj0⟩
        exact le_trans (Finset.inf'_le df (Finset.mem_univ p))
          (hpf p x (le_trans hx (Finset.inf'_le ρf (Finset.mem_univ p))) m)
      · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun i j hj0 hjq => ?_⟩
        exfalso; exact hS ⟨(i, ⟨j, hjq⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0⟩⟩
    have hfin_orb : ∃ d_orb > 0, ∃ ρ_orb > 0, ∀ (i₁ i₂ : Fin M) (j : ℕ), i₁ ≠ i₂ → j < q →
        ∀ x₁ x₂, |x₁ - pts i₁| ≤ ρ_orb → |x₂ - pts i₂| ≤ ρ_orb →
          ∀ m : ℤ, d_orb ≤ |P₀^[j] x₁ - x₂ - (m : ℝ)| := by
      let S' : Finset {p : Fin M × Fin M × Fin q // p.1 ≠ p.2.1} := Finset.univ
      by_cases hS' : S'.Nonempty
      · choose df hdf ρf hρf hpf using fun p : {p : Fin M × Fin M × Fin q // p.1 ≠ p.2.1} =>
          hsep_orb p.1.1 p.1.2.1 p.1.2.2.1 p.2 p.1.2.2.2
        refine ⟨S'.inf' hS' df, (Finset.lt_inf'_iff hS').mpr fun p _ => hdf p,
          S'.inf' hS' ρf, (Finset.lt_inf'_iff hS').mpr fun p _ => hρf p,
          fun i₁ i₂ j hne hjq x₁ x₂ hx₁ hx₂ m => ?_⟩
        let p : {p : Fin M × Fin M × Fin q // p.1 ≠ p.2.1} := ⟨(i₁, i₂, ⟨j, hjq⟩), hne⟩
        exact le_trans (Finset.inf'_le df (Finset.mem_univ p))
          (hpf p x₁ x₂ (le_trans hx₁ (Finset.inf'_le ρf (Finset.mem_univ p)))
            (le_trans hx₂ (Finset.inf'_le ρf (Finset.mem_univ p))) m)
      · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun i₁ i₂ j hne hjq => ?_⟩
        exfalso; exact hS' ⟨⟨(i₁, i₂, ⟨j, hjq⟩), hne⟩, Finset.mem_univ _⟩
    obtain ⟨d_per, hd_per, ρ_per, hρ_per, hper_sep⟩ := hfin_per
    obtain ⟨d_orb, hd_orb, ρ_orb, hρ_orb, horb_sep⟩ := hfin_orb
    set ρ_max := min ρ_per ρ_orb
    have hρ_max : 0 < ρ_max := lt_min hρ_per hρ_orb
    -- Now for each `i`, pick `r_i ≤ ρ_max` with sign change of `P₀^[q] x - x - ms i` and derivative margin `η_i`:
    have hloc_i' : ∀ i : Fin M, ∃ r > 0, r ≤ ρ_max ∧ ∃ η > 0,
        (∀ x ∈ Icc (pts i - r) (pts i + r),
          if sign_lt1 then (η ≤ deriv (P₀^[q]) x ∧ deriv (P₀^[q]) x ≤ 1 - η)
          else (1 + η ≤ deriv (P₀^[q]) x)) ∧
        ((P₀^[q] (pts i - r) - (pts i - r) - (ms i : ℝ)) *
         (P₀^[q] (pts i + r) - (pts i + r) - (ms i : ℝ)) < 0) ∧
        η ≤ |P₀^[q] (pts i - r) - (pts i - r) - (ms i : ℝ)| ∧
        η ≤ |P₀^[q] (pts i + r) - (pts i + r) - (ms i : ℝ)| := by
      intro i
      obtain ⟨r₁, hr₁, η₁, hη₁, hη₁_d, _, _, _⟩ := hloc_i i
      set r := min r₁ ρ_max
      have hr : 0 < r := lt_min hr₁ hρ_max
      have hr_le : r ≤ r₁ := min_le_left _ _
      let g : ℝ → ℝ := fun x => P₀^[q] x - x - (ms i : ℝ)
      have hg0 : g (pts i) = 0 := by dsimp only [g]; linarith [hms i]
      have hg_d : ∀ x, HasDerivAt g (deriv (P₀^[q]) x - 1) x := fun x =>
        (((contDiff_iterate_self hP₀_sm.1 q).differentiable (by simp)).differentiableAt.hasDerivAt.sub (hasDerivAt_id x)).sub_const _
      have hsub : Icc (pts i - r) (pts i + r) ⊆ Icc (pts i - r₁) (pts i + r₁) :=
        Icc_subset_Icc (by linarith) (by linarith)
      have hg_signs : g (pts i - r) * g (pts i + r) < 0 := by
        cases sign_lt1 with
        | true =>
          have hanti : StrictAntiOn g (Icc (pts i - r) (pts i + r)) :=
            strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun x _ => (hg_d x).continuousAt.continuousWithinAt)
              (fun x hx => by
                rw [(hg_d x).deriv]
                have h1 := hη₁_d x (hsub (interior_subset hx)); simp only [↓reduceIte] at h1; linarith)
          exact mul_neg_of_pos_of_neg
            (by rw [← hg0]; exact hanti ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith))
            (by rw [← hg0]; exact hanti ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith))
        | false =>
          have hmono : StrictMonoOn g (Icc (pts i - r) (pts i + r)) :=
            strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun x _ => (hg_d x).continuousAt.continuousWithinAt)
              (fun x hx => by
                rw [(hg_d x).deriv]
                have h1 := hη₁_d x (hsub (interior_subset hx)); simp only [Bool.false_eq_true, ↓reduceIte] at h1; linarith)
          exact mul_neg_of_neg_of_pos
            (by rw [← hg0]; exact hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith))
            (by rw [← hg0]; exact hmono ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith))
      have hne_l : g (pts i - r) ≠ 0 := fun h => by rw [h, zero_mul] at hg_signs; exact lt_irrefl _ hg_signs
      have hne_r : g (pts i + r) ≠ 0 := fun h => by rw [h, mul_zero] at hg_signs; exact lt_irrefl _ hg_signs
      set η := min η₁ (min |g (pts i - r)| |g (pts i + r)|)
      have hη : 0 < η := lt_min hη₁ (lt_min (abs_pos.mpr hne_l) (abs_pos.mpr hne_r))
      refine ⟨r, hr, min_le_right _ _, η, hη, fun x hx => ?_, hg_signs,
        le_trans (min_le_right _ _) (min_le_left _ _),
        le_trans (min_le_right _ _) (min_le_right _ _)⟩
      have h1 := hη₁_d x (hsub hx)
      have hη_le : η ≤ η₁ := min_le_left _ _
      cases sign_lt1 with
      | true => simp only [↓reduceIte] at h1 ⊢; constructor <;> linarith [h1.1, h1.2]
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at h1 ⊢; linarith
    choose rf hrf_pos hrf_le ηf hηf_pos hηf_d hηf_sign hηf_l hηf_r using hloc_i'
    set η_min := (Finset.univ : Finset (Fin M)).inf' hM_ne ηf
    have hη_min : 0 < η_min := (Finset.lt_inf'_iff hM_ne).mpr fun i _ => hηf_pos i
    set ε := min (η_min / 2) (min (d_per / 2) (d_orb / 2))
    refine ⟨ε, lt_min (half_pos hη_min) (lt_min (half_pos hd_per) (half_pos hd_orb)),
      fun P hP hC0 hC1 => ?_⟩
    -- For each `i`, find `pts' i ∈ [pts i - rf i, pts i + rf i]` with `P^[q] (pts' i) = pts' i + ms i` by IVT!
    have hex_i : ∀ i : Fin M, ∃ x ∈ Icc (pts i - rf i) (pts i + rf i), P^[q] x = x + (ms i : ℝ) := by
      intro i
      let gP : ℝ → ℝ := fun x => P^[q] x - x - (ms i : ℝ)
      let g0 : ℝ → ℝ := fun x => P₀^[q] x - x - (ms i : ℝ)
      have hgP_cont : ContinuousOn gP (Icc (pts i - rf i) (pts i + rf i)) :=
        (((contDiff_iterate_self hP.1 q).continuous.sub continuous_id).sub continuous_const).continuousOn
      have hηi : ε < ηf i :=
        lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le (half_lt_self hη_min) (Finset.inf'_le ηf (Finset.mem_univ i)))
      have hdiff_l : |gP (pts i - rf i) - g0 (pts i - rf i)| < ηf i := by
        have h1 := hC0 q le_rfl (pts i - rf i)
        have hrew : gP (pts i - rf i) - g0 (pts i - rf i) = P^[q] (pts i - rf i) - P₀^[q] (pts i - rf i) := by
          dsimp only [gP, g0]; ring
        rw [hrew]; exact lt_trans h1 hηi
      have hdiff_r : |gP (pts i + rf i) - g0 (pts i + rf i)| < ηf i := by
        have h1 := hC0 q le_rfl (pts i + rf i)
        have hrew : gP (pts i + rf i) - g0 (pts i + rf i) = P^[q] (pts i + rf i) - P₀^[q] (pts i + rf i) := by
          dsimp only [gP, g0]; ring
        rw [hrew]; exact lt_trans h1 hηi
      have hle : pts i - rf i ≤ pts i + rf i := by linarith [hrf_pos i]
      -- `gP` has the SAME strict sign as `g0` at both endpoints!
      rcases lt_or_gt_of_ne (show g0 (pts i - rf i) ≠ 0 from fun h => by
          have := hηf_sign i; change g0 (pts i - rf i) * g0 (pts i + rf i) < 0 at this
          rw [h, zero_mul] at this; exact lt_irrefl _ this) with hl_neg | hl_pos
      · have hr_pos : 0 < g0 (pts i + rf i) := by
          have := hηf_sign i; change g0 (pts i - rf i) * g0 (pts i + rf i) < 0 at this
          nlinarith
        have hgl : gP (pts i - rf i) < 0 := by
          have := hηf_l i; rw [abs_of_neg hl_neg] at this; linarith [(abs_lt.mp hdiff_l).2]
        have hgr : 0 < gP (pts i + rf i) := by
          have := hηf_r i; rw [abs_of_pos hr_pos] at this; linarith [(abs_lt.mp hdiff_r).1]
        have h0_mem : (0 : ℝ) ∈ Icc (gP (pts i - rf i)) (gP (pts i + rf i)) := ⟨le_of_lt hgl, le_of_lt hgr⟩
        obtain ⟨x, hxIcc, hgx⟩ := intermediate_value_Icc hle hgP_cont h0_mem
        exact ⟨x, hxIcc, by dsimp only [gP] at hgx; linarith⟩
      · have hr_neg : g0 (pts i + rf i) < 0 := by
          have := hηf_sign i; change g0 (pts i - rf i) * g0 (pts i + rf i) < 0 at this
          nlinarith
        have hgl : 0 < gP (pts i - rf i) := by
          have := hηf_l i; rw [abs_of_pos hl_pos] at this; linarith [(abs_lt.mp hdiff_l).1]
        have hgr : gP (pts i + rf i) < 0 := by
          have := hηf_r i; rw [abs_of_neg hr_neg] at this; linarith [(abs_lt.mp hdiff_r).2]
        have h0_mem : (0 : ℝ) ∈ Icc (gP (pts i + rf i)) (gP (pts i - rf i)) := ⟨le_of_lt hgr, le_of_lt hgl⟩
        obtain ⟨x, hxIcc, hgx⟩ := intermediate_value_Icc' hle hgP_cont h0_mem
        exact ⟨x, hxIcc, by dsimp only [gP] at hgx; linarith⟩
    choose pts' hpts'_mem hpts'_fix using hex_i
    refine ⟨pts', fun i => ⟨hq_pos, ⟨ms i, hpts'_fix i⟩, fun j hj0 hjq m hm => ?_⟩,
      fun i => ?_, fun i₁ i₂ hne ⟨j, m, hm⟩ => ?_⟩
    · have hcl_x : |pts' i - pts i| ≤ ρ_per := by
        have h1 : |pts' i - pts i| ≤ rf i := abs_le.mpr ⟨by linarith [(hpts'_mem i).1], by linarith [(hpts'_mem i).2]⟩
        exact le_trans h1 (le_trans (hrf_le i) (min_le_left _ _))
      have hsep := hper_sep i j hj0 hjq (pts' i) hcl_x m
      have hC0j := hC0 j (le_of_lt hjq) (pts' i)
      have hrew : P₀^[j] (pts' i) - pts' i - (m : ℝ) = -(P^[j] (pts' i) - P₀^[j] (pts' i)) := by linarith
      rw [hrew, abs_neg] at hsep
      have hε_per : ε ≤ d_per / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      linarith
    · have hηi : ε < ηf i :=
        lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le (half_lt_self hη_min) (Finset.inf'_le ηf (Finset.mem_univ i)))
      have hd0 := hηf_d i (pts' i) (hpts'_mem i)
      have hcl := abs_lt.mp (lt_trans (hC1 (pts' i)) hηi)
      cases sign_lt1 with
      | true => simp only [↓reduceIte] at hd0 ⊢; constructor <;> linarith [hd0.1, hd0.2]
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at hd0 ⊢; linarith
    · -- Reduce `j` modulo `q` (since `P^[q] (pts' i₁) = pts' i₁ + ms i₁`, `P^[j] (pts' i₁) ≡ P^[j % q] (pts' i₁) (mod ℤ)`!):
      have hmod : ∃ m' : ℤ, P^[j % q] (pts' i₁) = pts' i₂ + (m' : ℝ) := by
        have hq_mul : ∀ (k : ℕ) (r : ℕ), P^[r + k * q] (pts' i₁) = P^[r] (pts' i₁) + ((k : ℤ) * ms i₁ : ℤ) := by
          intro k
          induction k with
          | zero => intro r; simp
          | succ k ih =>
            intro r
            have hidx : r + (k + 1) * q = q + (r + k * q) := by ring
            rw [hidx, Function.iterate_add_apply, ih r]
            have hadd := (P ^ q).map_add_int (P^[r] (pts' i₁)) ((k : ℤ) * ms i₁)
            rw [CircleDeg1Lift.coe_pow] at hadd
            -- Also `P^[q] (P^[r] x) = P^[r] (P^[q] x) = P^[r] (x + ms i₁) = P^[r] x + ms i₁`:
            have hcomm : P^[q] (P^[r] (pts' i₁)) = P^[r] (pts' i₁) + (ms i₁ : ℝ) := by
              rw [← Function.iterate_add_apply, add_comm q r, Function.iterate_add_apply, hpts'_fix i₁]
              have h1 := (P ^ r).map_add_int (pts' i₁) (ms i₁)
              rwa [CircleDeg1Lift.coe_pow] at h1
            rw [hadd, hcomm]; push_cast; ring
        have hdiv := hq_mul (j / q) (j % q)
        rw [show j % q + j / q * q = j by rw [mul_comm]; exact Nat.mod_add_div j q, hm] at hdiv
        exact ⟨m - (j / q : ℤ) * ms i₁, by push_cast at hdiv ⊢; linarith⟩
      obtain ⟨m', hm'⟩ := hmod
      have hcl1 : |pts' i₁ - pts i₁| ≤ ρ_orb := le_trans
        (abs_le.mpr ⟨by linarith [(hpts'_mem i₁).1], by linarith [(hpts'_mem i₁).2]⟩)
        (le_trans (hrf_le i₁) (min_le_right _ _))
      have hcl2 : |pts' i₂ - pts i₂| ≤ ρ_orb := le_trans
        (abs_le.mpr ⟨by linarith [(hpts'_mem i₂).1], by linarith [(hpts'_mem i₂).2]⟩)
        (le_trans (hrf_le i₂) (min_le_right _ _))
      have hsep := horb_sep i₁ i₂ (j % q) hne (Nat.mod_lt j hq_pos) (pts' i₁) (pts' i₂) hcl1 hcl2 m'
      have hC0j := hC0 (j % q) (le_of_lt (Nat.mod_lt j hq_pos)) (pts' i₁)
      have hrew : P₀^[j % q] (pts' i₁) - pts' i₂ - (m' : ℝ) = -(P^[j % q] (pts' i₁) - P₀^[j % q] (pts' i₁)) := by linarith
      rw [hrew, abs_neg] at hsep
      have hε_orb : ε ≤ d_orb / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      linarith
  obtain ⟨ε₁, hε₁, hpa⟩ := hpersist attr₀ true ha_per (fun i => by simpa using ha_hyp i) ha_disj
  obtain ⟨ε₂, hε₂, hpr⟩ := hpersist repel₀ false hr_per (fun i => by simpa using hr_hyp i) hr_disj
  set ε_it := min ε₁ ε₂
  have hε_it : 0 < ε_it := lt_min hε₁ hε₂
  -- Combine `iterate_C1_close` over all `k ≤ q`!
  have hfin_it : ∃ δ_P > 0, ∀ P : CircleDeg1Lift, IsSmoothCircleDiffeoLift P →
      (∀ x, |P x - torusReturnLift V₀ lam₀ x| < δ_P) → (∀ x, |deriv P x - deriv (torusReturnLift V₀ lam₀) x| < δ_P) →
      (∀ k ≤ q, ∀ x, |P^[k] x - (torusReturnLift V₀ lam₀)^[k] x| < ε_it) ∧
      (∀ x, |deriv (P^[q]) x - deriv ((torusReturnLift V₀ lam₀)^[q]) x| < ε_it) := by
    choose δf hδf hpf using fun k : Fin (q + 1) => iterate_C1_close hP₀_sm k.1 ε_it hε_it
    have hne : (Finset.univ : Finset (Fin (q + 1))).Nonempty := ⟨0, Finset.mem_univ 0⟩
    refine ⟨Finset.univ.inf' hne δf, (Finset.lt_inf'_iff hne).mpr fun k _ => hδf k,
      fun P hP h0 h1 => ⟨fun k hk x => ?_, fun x => ?_⟩⟩
    · let kf : Fin (q + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
      exact (hpf kf P hP (fun y => lt_of_lt_of_le (h0 y) (Finset.inf'_le δf (Finset.mem_univ kf)))
        (fun y => lt_of_lt_of_le (h1 y) (Finset.inf'_le δf (Finset.mem_univ kf)))).1 x
    · let qf : Fin (q + 1) := ⟨q, Nat.lt_succ_self q⟩
      exact (hpf qf P hP (fun y => lt_of_lt_of_le (h0 y) (Finset.inf'_le δf (Finset.mem_univ qf)))
        (fun y => lt_of_lt_of_le (h1 y) (Finset.inf'_le δf (Finset.mem_univ qf)))).2 x
  obtain ⟨δ_P, hδ_P, hδ_P_prop⟩ := hfin_it
  obtain ⟨δ_V, hδ_V, hC1_V⟩ := torusReturnLift_C1_continuous hV₀.1 hlam₀_Icc hδ_P
  refine ⟨δ_V, hδ_V, fun ⟨V, hV⟩ hdist => ?_⟩
  obtain ⟨hV_pos, hV_C0, hV_C1⟩ := hC1_V V lam₀ (Metric.mem_ball.mp hdist) hlam₀_Icc (by simp [hδ_V])
  have hP_spec := torusReturnLift_spec hV_pos hlam₀_Icc
  obtain ⟨hCk, hCq⟩ := hδ_P_prop (torusReturnLift V lam₀) hP_spec.2.2.1 hV_C0 hV_C1
  obtain ⟨attr', ha1, ha2, ha3⟩ := hpa (torusReturnLift V lam₀) hP_spec.2.2.1
    (fun k hk x => lt_of_lt_of_le (hCk k hk x) (min_le_left _ _))
    (fun x => lt_of_lt_of_le (hCq x) (min_le_left _ _))
  obtain ⟨repel', hr1, hr2, hr3⟩ := hpr (torusReturnLift V lam₀) hP_spec.2.2.1
    (fun k hk x => lt_of_lt_of_le (hCk k hk x) (min_le_right _ _))
    (fun x => lt_of_lt_of_le (hCq x) (min_le_right _ _))
  exact ⟨q, lam₀, hQq, hlam₀_Ioo, torusReturnLift V lam₀, hP_spec.1,
    ⟨attr', ha1, fun i => by simpa using ha2 i, ha3⟩,
    ⟨repel', hr1, fun i => by simpa using hr2 i, hr3⟩⟩

/-! ## 3. Density of `UHyp` inside `VVar` via Yoccoz conjugacy & 2-step explicit bump perturbation -/

/-- Construct a `C^∞` normalized bump function `ξ : ℝ → ℝ` supported inside `(c - r, c + r)`
with `∫ s in (c - r)..(c + r), ξ s = 1`. -/
lemma exists_smooth_unit_bump {c r : ℝ} (hr : 0 < r) :
    ∃ ξ : ℝ → ℝ, ContDiff ℝ ∞ ξ ∧
      (∀ t, 0 ≤ ξ t) ∧
      (∀ t, |t - c| ≥ r → ξ t = 0) ∧
      (∫ s in (c - r)..(c + r), ξ s) = 1 := by
  let b : ContDiffBump c := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hb_cd : ContDiff ℝ ∞ b := b.contDiff
  have hb_nn : ∀ t, 0 ≤ b t := fun t => b.nonneg
  have hb_zero : ∀ t, |t - c| ≥ r → b t = 0 := fun t ht =>
    b.zero_of_le_dist (by simpa [Real.dist_eq] using ht)
  have hI_pos : 0 < ∫ s in (c - r)..(c + r), b s := by
    have hsub1 : ∫ s in (c - r)..(c - r / 2), b s ≥ 0 :=
      intervalIntegral.integral_nonneg (by linarith) (fun s _ => hb_nn s)
    have hsub2 : ∫ s in (c - r / 2)..(c + r / 2), b s = r := by
      have heq : EqOn b (fun _ => (1 : ℝ)) (Icc (c - r / 2) (c + r / 2)) := fun s hs =>
        b.one_of_mem_closedBall (by
          rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; dsimp only [b]; constructor <;> linarith [hs.1, hs.2])
      rw [intervalIntegral.integral_congr (fun s hs => heq (by rwa [uIcc_of_le (by linarith)] at hs)),
        intervalIntegral.integral_const, smul_eq_mul, mul_one]
      ring
    have hsub3 : ∫ s in (c + r / 2)..(c + r), b s ≥ 0 :=
      intervalIntegral.integral_nonneg (by linarith) (fun s _ => hb_nn s)
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hb_cd.continuous.intervalIntegrable (μ := MeasureTheory.volume) (c - r) (c - r / 2))
      (hb_cd.continuous.intervalIntegrable (μ := MeasureTheory.volume) (c - r / 2) (c + r / 2))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hb_cd.continuous.intervalIntegrable (μ := MeasureTheory.volume) (c - r) (c + r / 2))
      (hb_cd.continuous.intervalIntegrable (μ := MeasureTheory.volume) (c + r / 2) (c + r))
    linarith
  set I := ∫ s in (c - r)..(c + r), b s
  refine ⟨fun t => b t / I, hb_cd.div_const I, fun t => div_nonneg (hb_nn t) (le_of_lt hI_pos),
    fun t ht => by dsimp only; rw [hb_zero t ht, zero_div], ?_⟩
  rw [intervalIntegral.integral_div, div_self (ne_of_gt hI_pos)]

/-- Smooth inverse of a `C^∞` circle diffeomorphism lift `h` (`IsSmoothCircleDiffeoLift h`). -/
lemma exists_smooth_inv_circle_diffeo {h : ℝ → ℝ} (hh : IsSmoothCircleDiffeoLift h) :
    ∃ hInv : ℝ → ℝ, IsSmoothCircleDiffeoLift hInv ∧
      (∀ x, hInv (h x) = x) ∧ (∀ y, h (hInv y) = y) := by
  have hmono : StrictMono h := strictMono_of_deriv_pos hh.2.2
  have hadd_int : ∀ (x : ℝ) (k : ℤ), h (x + k) = h x + k := fun x k => by
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih => rw [Int.cast_add, Int.cast_one, ← add_assoc, hh.2.1, ih]; ring
    | pred n ih =>
      have hs := hh.2.1 (x + (-(n : ℝ) - 1))
      have ha : x + (-(n : ℝ) - 1) + 1 = x + (↑(-(n : ℤ)) : ℝ) := by push_cast; ring
      have hb : x + (↑(-(n : ℤ) - 1) : ℝ) = x + (-(n : ℝ) - 1) := by push_cast; ring
      have h1 : h (x + (↑(-(n : ℤ) - 1) : ℝ)) + 1 = h (x + (↑(-(n : ℤ)) : ℝ)) := by rw [hb, ← hs, ha]
      push_cast at h1 ih ⊢; linarith
  have hsurj : Function.Surjective h := by
    intro y
    set a : ℤ := ⌊y - h 0⌋ - 1
    set b : ℤ := ⌈y - h 0⌉ + 1
    have hab : (a : ℝ) ≤ (b : ℝ) := by
      have h1 : (⌊y - h 0⌋ : ℝ) ≤ y - h 0 := Int.floor_le _
      have h2 : y - h 0 ≤ (⌈y - h 0⌉ : ℝ) := Int.le_ceil _
      push_cast [a, b]; linarith
    have ha : h (a : ℝ) ≤ y := by
      have : h (0 + (a : ℝ)) = h 0 + (a : ℝ) := hadd_int 0 a
      rw [zero_add] at this
      have h1 : (⌊y - h 0⌋ : ℝ) ≤ y - h 0 := Int.floor_le _
      push_cast [a] at this ⊢; linarith
    have hb : y ≤ h (b : ℝ) := by
      have : h (0 + (b : ℝ)) = h 0 + (b : ℝ) := hadd_int 0 b
      rw [zero_add] at this
      have h2 : y - h 0 ≤ (⌈y - h 0⌉ : ℝ) := Int.le_ceil _
      push_cast [b] at this ⊢; linarith
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc hab hh.1.continuous.continuousOn ⟨ha, hb⟩
    exact ⟨x, hx⟩
  let hInv : ℝ → ℝ := Function.invFun h
  have hright : ∀ y, h (hInv y) = y := fun y => Function.invFun_eq (hsurj y)
  have hleft : ∀ x, hInv (h x) = x := fun x => hmono.injective (hright (h x))
  have hInv_add : ∀ y, hInv (y + 1) = hInv y + 1 := fun y =>
    hmono.injective (by rw [hright, hh.2.1, hright])
  have hInv_cd : ContDiff ℝ ∞ hInv := by
    rw [contDiff_iff_contDiffAt]
    intro y
    set x := hInv y
    have hxy : h x = y := hright y
    have hd_pos : 0 < deriv h x := hh.2.2 x
    let L : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv h x) (ne_of_gt hd_pos))
    have hfd : HasStrictFDerivAt h (L : ℝ →L[ℝ] ℝ) x := by
      have hsd : HasStrictDerivAt h (deriv h x) x :=
        hh.1.contDiffAt.hasStrictDerivAt ((hh.1.differentiable (by simp)).differentiableAt.hasDerivAt) (by simp)
      have h1 := hsd.hasStrictFDerivAt
      convert h1 using 1
      apply ContinuousLinearMap.ext; intro u
      simp [L, ContinuousLinearEquiv.unitsEquivAut, smul_eq_mul]
    have hloc_cd : ContDiffAt ℝ ∞ (hfd.localInverse h L x) y := by
      rw [← hxy]
      exact (hh.1.contDiffAt).to_localInverse hfd.hasFDerivAt (by simp)
    have hev : hInv =ᶠ[𝓝 y] hfd.localInverse h L x := by
      have hev_r := hfd.eventually_right_inverse
      rw [hxy] at hev_r
      filter_upwards [hev_r] with z hz
      exact hmono.injective ((hright z).trans hz.symm)
    exact hloc_cd.congr_of_eventuallyEq hev
  have hInv_dpos : ∀ y, 0 < deriv hInv y := fun y => by
    have hd1 : HasDerivAt h (deriv h (hInv y)) (hInv y) :=
      (hh.1.differentiable (by simp)).differentiableAt.hasDerivAt
    have hd2 : HasDerivAt hInv (deriv hInv y) y :=
      (hInv_cd.differentiable (by simp)).differentiableAt.hasDerivAt
    have hcomp : HasDerivAt (fun z => h (hInv z)) (deriv h (hInv y) * deriv hInv y) y :=
      hd1.comp y hd2
    have hid : (fun z => h (hInv z)) = id := funext hright
    rw [hid] at hcomp
    have heq : deriv h (hInv y) * deriv hInv y = 1 := hcomp.unique (hasDerivAt_id y)
    have hpos : 0 < deriv h (hInv y) := hh.2.2 (hInv y)
    nlinarith
  exact ⟨hInv, ⟨hInv_cd, hInv_add, hInv_dpos⟩, hleft, hright⟩

/-- Smooth inverse flow `Ψ(t, z)` of `Φ(t, x) = odeFlow f t x` (`Φ(t, Ψ(t, z)) = z` and
`Ψ(t, Φ(t, x)) = x`). -/
lemma exists_smooth_inv_odeFlow {f : ℝ × ℝ → ℝ} {M K : NNReal}
    (hf_cd : ContDiff ℝ ∞ f) (hf_bdd : ∀ t x, ‖f (t, x)‖ ≤ M)
    (hf_lip : ∀ t, LipschitzWith K (fun x => f (t, x)))
    (hf_per : ∀ t x, f (t, x + 1) = f (t, x)) :
    ∃ Ψ : ℝ → ℝ → ℝ,
      ContDiff ℝ ∞ (fun p : ℝ × ℝ => Ψ p.1 p.2) ∧
      (∀ t x, Ψ t (odeFlow f t x) = x) ∧
      (∀ t z, odeFlow f t (Ψ t z) = z) ∧
      (∀ t z, Ψ t (z + 1) = Ψ t z + 1) := by
  have hΦ_cd : ContDiff ℝ ∞ (fun p : ℝ × ℝ => odeFlow f p.1 p.2) :=
    odeFlow_contDiff_infty hf_cd hf_bdd hf_lip
  have hΦ_dpos : ∀ t x, 0 < deriv (fun y => odeFlow f t y) x := fun t x => by
    rw [(odeFlow_hasDerivAt_x (hf_cd.of_le (by simp)) hf_bdd hf_lip t x).deriv]
    exact Real.exp_pos _
  have hΦ_add : ∀ t x, odeFlow f t (x + 1) = odeFlow f t x + 1 :=
    odeFlow_add_one hf_cd.continuous hf_bdd hf_lip hf_per
  -- For each `t`, `x ↦ odeFlow f t x` is a smooth circle diffeo lift, hence has a unique inverse `Ψ t`:
  have hinv_t : ∀ t : ℝ, ∃ ψ : ℝ → ℝ,
      (∀ x, ψ (odeFlow f t x) = x) ∧ (∀ z, odeFlow f t (ψ z) = z) ∧ (∀ z, ψ (z + 1) = ψ z + 1) := by
    intro t
    have hsm : IsSmoothCircleDiffeoLift (fun x => odeFlow f t x) :=
      ⟨hΦ_cd.comp (contDiff_const.prodMk contDiff_id), hΦ_add t, hΦ_dpos t⟩
    obtain ⟨ψ, hψ_sm, hleft, hright⟩ := exists_smooth_inv_circle_diffeo hsm
    exact ⟨ψ, hleft, hright, hψ_sm.2.1⟩
  choose Ψ hΨ_left hΨ_right hΨ_add using hinv_t
  -- Prove `ContDiff ℝ ∞ (fun p => (p.1, Ψ p.1 p.2))` using `ContDiffAt.to_localInverse` on
  -- `F(t, x) = (t, odeFlow f t x)`!
  let F : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, odeFlow f p.1 p.2)
  have hF_cd : ContDiff ℝ ∞ F := contDiff_fst.prodMk hΦ_cd
  have hF_inj : Function.Injective F := by
    rintro ⟨t₁, x₁⟩ ⟨t₂, x₂⟩ heq
    have ht : t₁ = t₂ := congrArg Prod.fst heq
    subst ht
    have hx : odeFlow f t₁ x₁ = odeFlow f t₁ x₂ := congrArg Prod.snd heq
    have := congrArg (Ψ t₁) hx
    rw [hΨ_left, hΨ_left] at this
    exact Prod.ext rfl this
  have hG_cd : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.1, Ψ p.1 p.2)) := by
    rw [contDiff_iff_contDiffAt]
    rintro ⟨t, z⟩
    set x := Ψ t z
    have hFtx : F (t, x) = (t, z) := Prod.ext rfl (hΨ_right t z)
    set a := f (t, z)
    set b := deriv (fun y => odeFlow f t y) x
    have hb_pos : 0 < b := hΦ_dpos t x
    let L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
      { toFun := fun v => (v.1, a * v.1 + b * v.2)
        invFun := fun w => (w.1, (w.2 - a * w.1) / b)
        map_add' := fun u v => by ext <;> simp <;> ring
        map_smul' := fun c v => by ext <;> simp <;> ring
        left_inv := fun ⟨v1, v2⟩ => Prod.ext rfl (by dsimp; field_simp [ne_of_gt hb_pos]; ring)
        right_inv := fun ⟨w1, w2⟩ => Prod.ext rfl (by dsimp; field_simp [ne_of_gt hb_pos]; ring)
        continuous_toFun := continuous_fst.prodMk ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))
        continuous_invFun := continuous_fst.prodMk (((continuous_snd.sub (continuous_const.mul continuous_fst)).div_const b)) }
    have hF_sfd : HasStrictFDerivAt F (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (t, x) := by
      have hfd1 := (hF_cd.contDiffAt (x := (t, x))).hasStrictFDerivAt
        ((hF_cd.differentiable (by simp)).differentiableAt.hasFDerivAt) (by simp)
      have heqL : fderiv ℝ F (t, x) = (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := by
        have h1 : HasFDerivAt F (fderiv ℝ F (t, x)) (t, x) := hfd1.hasFDerivAt
        apply ContinuousLinearMap.ext; rintro ⟨v1, v2⟩
        have hdt : fderiv ℝ F (t, x) (1, 0) = (1, a) := by
          have hp1 : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : ℝ)) t :=
            (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
          have hd := h1.comp_hasDerivAt t hp1
          have hspec := (odeFlow_spec hf_cd.continuous hf_bdd hf_lip x).2 t
          have hd2 : HasDerivAt (fun s => F (s, x)) (1, f (t, odeFlow f t x)) t :=
            (hasDerivAt_id t).prodMk hspec
          have he := hd.unique hd2
          rwa [hΨ_right t z] at he
        have hdx : fderiv ℝ F (t, x) (0, 1) = (0, b) := by
          have hp2 : HasDerivAt (fun y : ℝ => (t, y)) ((0 : ℝ), (1 : ℝ)) x :=
            (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
          have hd := h1.comp_hasDerivAt x hp2
          have hd2 : HasDerivAt (fun y => F (t, y)) (0, b) x :=
            (hasDerivAt_const x t).prodMk ((hΦ_cd.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) |>.differentiableAt.hasDerivAt)
          exact hd.unique hd2
        have hlin : (v1, v2) = v1 • ((1 : ℝ), (0 : ℝ)) + v2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
        rw [hlin, map_add, map_smul, map_smul, hdt, hdx]
        ext <;> simp [L, smul_eq_mul] <;> ring
      rwa [heqL] at hfd1
    have hloc := (hF_cd.contDiffAt (x := (t, x))).to_localInverse hF_sfd.hasFDerivAt (by simp)
    rw [hFtx] at hloc
    have hev : (fun p : ℝ × ℝ => (p.1, Ψ p.1 p.2)) =ᶠ[𝓝 (t, z)] hF_sfd.localInverse F L (t, x) := by
      have hev_r := hF_sfd.eventually_right_inverse
      rw [hFtx] at hev_r
      filter_upwards [hev_r] with p hp
      exact hF_inj (by
        have h1 : F (p.1, Ψ p.1 p.2) = p := Prod.ext rfl (hΨ_right p.1 p.2)
        exact h1.trans hp.symm)
    exact hloc.congr_of_eventuallyEq hev
  exact ⟨Ψ, contDiff_snd.comp hG_cd, hΨ_left, hΨ_right, hΨ_add⟩

/-- Density of `UHyp M_seq a b Q` inside `VVar a b`: around any `V ∈ VVar a b` and `ε > 0`,
there is `V_new ∈ UHyp M_seq a b Q` with `dist V_new V < ε`. -/
lemma dense_UHyp_in_VVar
    (hYoc : YoccozSmoothConjugacy)
    (M_seq : ℕ → ℕ) (hM : ∀ q, 0 < M_seq q)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (Q : ℕ) :
    ∀ V ∈ VVar a b, ∀ ε > 0, ∃ W ∈ UHyp M_seq a b Q, dist W V < ε := by
  rintro ⟨V, hV⟩ ⟨l₁, hl₁, l₂, hl₂, hne⟩ ε hε
  -- Ensure `W` also stays inside `UTorus` (since `UTorus` is open!):
  obtain ⟨ε₀, hε₀, hball_U⟩ := Metric.isOpen_iff.mp isOpen_UTorus V hV
  set ε' := min ε ε₀
  have hε' : 0 < ε' := lt_min hε hε₀
  -- Step 1: Pick `lam₀ ∈ Ioo a b` where `α := liftedRotNum V lam₀` is Diophantine!
  have hrot_cont : ContinuousOn (fun l => liftedRotNum V l) (Icc 0 1) := by
    intro l hl
    rw [Metric.continuousWithinAt_iff]
    intro r hr
    obtain ⟨δ, hδ, hprop⟩ := liftedRotNum_continuous hV.1 hl hr
    exact ⟨δ, hδ, fun l' hl' hdist => (hprop V l' (by simp [hδ]) hl' (by simpa [Real.dist_eq] using hdist)).2⟩
  have hdioph : ∃ lam₀ ∈ Ioo a b, IsDiophantine (liftedRotNum V lam₀) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨α, hα_Ioo, hα_dio⟩ := exists_diophantine_in_Ioo hlt
      rcases le_total l₁ l₂ with hle | hle
      · have hsub : Icc l₁ l₂ ⊆ Icc (0 : ℝ) 1 := fun l hl =>
          ⟨le_trans ha (le_trans (le_of_lt hl₁.1) hl.1), le_trans hl.2 (le_trans (le_of_lt hl₂.2) hb)⟩
        obtain ⟨lam₀, hlam₀_Icc, hlam₀_eq⟩ := intermediate_value_Icc hle (hrot_cont.mono hsub)
          ⟨le_of_lt hα_Ioo.1, le_of_lt hα_Ioo.2⟩
        exact ⟨lam₀, ⟨lt_of_lt_of_le hl₁.1 hlam₀_Icc.1, lt_of_le_of_lt hlam₀_Icc.2 hl₂.2⟩, by simpa only [hlam₀_eq] using hα_dio⟩
      · have hsub : Icc l₂ l₁ ⊆ Icc (0 : ℝ) 1 := fun l hl =>
          ⟨le_trans ha (le_trans (le_of_lt hl₂.1) hl.1), le_trans hl.2 (le_trans (le_of_lt hl₁.2) hb)⟩
        obtain ⟨lam₀, hlam₀_Icc, hlam₀_eq⟩ := intermediate_value_Icc' hle (hrot_cont.mono hsub)
          ⟨le_of_lt hα_Ioo.1, le_of_lt hα_Ioo.2⟩
        exact ⟨lam₀, ⟨lt_of_lt_of_le hl₂.1 hlam₀_Icc.1, lt_of_le_of_lt hlam₀_Icc.2 hl₁.2⟩, by simpa only [hlam₀_eq] using hα_dio⟩
    · obtain ⟨α, hα_Ioo, hα_dio⟩ := exists_diophantine_in_Ioo hgt
      rcases le_total l₂ l₁ with hle | hle
      · have hsub : Icc l₂ l₁ ⊆ Icc (0 : ℝ) 1 := fun l hl =>
          ⟨le_trans ha (le_trans (le_of_lt hl₂.1) hl.1), le_trans hl.2 (le_trans (le_of_lt hl₁.2) hb)⟩
        obtain ⟨lam₀, hlam₀_Icc, hlam₀_eq⟩ := intermediate_value_Icc hle (hrot_cont.mono hsub)
          ⟨le_of_lt hα_Ioo.1, le_of_lt hα_Ioo.2⟩
        exact ⟨lam₀, ⟨lt_of_lt_of_le hl₂.1 hlam₀_Icc.1, lt_of_le_of_lt hlam₀_Icc.2 hl₁.2⟩, by simpa only [hlam₀_eq] using hα_dio⟩
      · have hsub : Icc l₁ l₂ ⊆ Icc (0 : ℝ) 1 := fun l hl =>
          ⟨le_trans ha (le_trans (le_of_lt hl₁.1) hl.1), le_trans hl.2 (le_trans (le_of_lt hl₂.2) hb)⟩
        obtain ⟨lam₀, hlam₀_Icc, hlam₀_eq⟩ := intermediate_value_Icc' hle (hrot_cont.mono hsub)
          ⟨le_of_lt hα_Ioo.1, le_of_lt hα_Ioo.2⟩
        exact ⟨lam₀, ⟨lt_of_lt_of_le hl₁.1 hlam₀_Icc.1, lt_of_le_of_lt hlam₀_Icc.2 hl₂.2⟩, by simpa only [hlam₀_eq] using hα_dio⟩
  obtain ⟨lam₀, hlam₀_Ioo, hα_dio⟩ := hdioph
  have hlam₀_Icc : lam₀ ∈ Icc (0 : ℝ) 1 := ⟨le_trans ha (le_of_lt hlam₀_Ioo.1), le_trans (le_of_lt hlam₀_Ioo.2) hb⟩
  set P₀ := torusReturnLift V lam₀
  set α := P₀.translationNumber
  have hP₀_spec := torusReturnLift_spec hV.1 hlam₀_Icc
  -- Step 2: Apply Yoccoz smooth conjugacy to `P₀`!
  obtain ⟨h, hh_sm, hh_conj⟩ := hYoc P₀ hP₀_spec.2.2.1 hα_dio
  obtain ⟨hInv, hhInv_sm, hh_left, hh_right⟩ := exists_smooth_inv_circle_diffeo hh_sm
  -- Step 3: Smooth flow `Φ`, smooth inverse flow `Ψ`, and smooth `u(t, z) = h(Ψ t z)` and `J(t, z)`!
  obtain ⟨hf_cd, hf_pert, hf_perx, Mf, Kf, hMf_bdd, hKf_lip⟩ := torusSlope_props hV.1 hlam₀_Icc
  let Φ : ℝ → ℝ → ℝ := odeFlow (torusSlope V lam₀)
  have hΦ_cd : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Φ p.1 p.2) := odeFlow_contDiff_infty hf_cd hMf_bdd hKf_lip
  obtain ⟨Ψ, hΨ_cd, hΨ_left, hΨ_right, hΨ_add⟩ := exists_smooth_inv_odeFlow hf_cd hMf_bdd hKf_lip hf_perx
  -- `J(t, z) = ∂_x Φ (t, Ψ t z) / deriv h (Ψ t z)`:
  let dΦx : ℝ × ℝ → ℝ := fun p => deriv (fun y => Φ p.1 y) p.2
  have hdΦx_cd : ContDiff ℝ ∞ dΦx := by
    have heq : dΦx = fun p => fderiv ℝ (fun q : ℝ × ℝ => Φ q.1 q.2) p (0, 1) := by
      funext ⟨t, x⟩
      have h1 := (hΦ_cd.differentiable (by simp)).differentiableAt (x := (t, x)) |>.hasFDerivAt
      have h2 : HasDerivAt (fun y : ℝ => (t, y)) ((0 : ℝ), (1 : ℝ)) x :=
        (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
      exact (h1.comp_hasDerivAt x h2).deriv
    rw [heq]; exact (hΦ_cd.fderiv_right (by simp)).clm_apply contDiff_const
  have hdh_cd : ContDiff ℝ ∞ (deriv h) := by
    have heq : deriv h = fun x => fderiv ℝ h x 1 := funext fun x => by
      have h1 : HasDerivAt h (deriv h x) x := (hh_sm.1.differentiable (by simp)).differentiableAt.hasDerivAt
      have h2 := h1.hasFDerivAt.fderiv
      simp [h2]
    rw [heq]; exact (hh_sm.1.fderiv_right (by simp)).clm_apply contDiff_const
  let J : ℝ × ℝ → ℝ := fun p => dΦx (p.1, Ψ p.1 p.2) / deriv h (Ψ p.1 p.2)
  have hJ_cd : ContDiff ℝ ∞ J :=
    (hdΦx_cd.comp (contDiff_fst.prodMk hΨ_cd)).div
      (hdh_cd.comp hΨ_cd)
      (fun p => ne_of_gt (hh_sm.2.2 _))
  have hJ_perx : ∀ t z, J (t, z + 1) = J (t, z) := fun t z => by
    dsimp only [J, dΦx]
    rw [hΨ_add t z]
    have h1 : deriv (fun y => Φ t y) (Ψ t z + 1) = deriv (fun y => Φ t y) (Ψ t z) := by
      have heq : (fun y => Φ t (y + 1)) = fun y => Φ t y + 1 :=
        funext fun y => odeFlow_add_one hf_cd.continuous hMf_bdd hKf_lip hf_perx t y
      have h2 := deriv_comp_add_const (fun y => Φ t y) 1 (Ψ t z)
      rw [heq, deriv_add_const] at h2; exact h2.symm
    have h2 : deriv h (Ψ t z + 1) = deriv h (Ψ t z) := by
      have heq : (fun y => h (y + 1)) = fun y => h y + 1 := funext hh_sm.2.1
      have h3 := deriv_comp_add_const h 1 (Ψ t z)
      rw [heq, deriv_add_const] at h3; exact h3.symm
    rw [h1, h2]
  let uCoord : ℝ × ℝ → ℝ := fun p => h (Ψ p.1 p.2)
  have hu_cd : ContDiff ℝ ∞ uCoord := hh_sm.1.comp hΨ_cd
  have hu_add : ∀ t z, uCoord (t, z + 1) = uCoord (t, z) + 1 := fun t z => by
    dsimp only [uCoord]; rw [hΨ_add, hh_sm.2.1]
  -- Step 4: Smooth bumps `β(lam)` (in `(a, b)` with `β lam₀ = 1`), `ξ₂` (in `(1/8, 3/8)`), `ξ₁` (in `(5/8, 7/8)`):
  set r_lam := min (lam₀ - a) (b - lam₀) / 2
  have hr_lam : 0 < r_lam := half_pos (lt_min (sub_pos.mpr hlam₀_Ioo.1) (sub_pos.mpr hlam₀_Ioo.2))
  let β_bump : ContDiffBump lam₀ := ⟨r_lam / 2, r_lam, half_pos hr_lam, half_lt_self hr_lam⟩
  have hβ_cd : ContDiff ℝ ∞ β_bump := β_bump.contDiff
  have hβ_one : β_bump lam₀ = 1 := β_bump.one_of_mem_closedBall (Metric.mem_closedBall_self (le_of_lt (half_pos hr_lam)))
  obtain ⟨ξ₂, hξ₂_cd, hξ₂_nn, hξ₂_supp, hξ₂_int⟩ := exists_smooth_unit_bump (c := (1 / 4 : ℝ)) (r := (1 / 8 : ℝ)) (by norm_num)
  obtain ⟨ξ₁, hξ₁_cd, hξ₁_nn, hξ₁_supp, hξ₁_int⟩ := exists_smooth_unit_bump (c := (3 / 4 : ℝ)) (r := (1 / 8 : ℝ)) (by norm_num)
  -- Helper: extending any `C^∞` function `F : ℝ × ℝ → ℝ` that vanishes for `t ∉ (1/8, 7/8)`
  -- `1`-periodically in `t` yields a `C^∞` function on `ℝ × ℝ`!
  have hper_ext_cd : ∀ (F : ℝ × ℝ → ℝ), ContDiff ℝ ∞ F →
      (∀ t z, (t ≤ 1 / 8 ∨ 7 / 8 ≤ t) → F (t, z) = 0) →
      ContDiff ℝ ∞ (fun p : ℝ × ℝ => F (Int.fract p.1, p.2)) := by
    intro F hF_cd hF_zero
    rw [contDiff_iff_contDiffAt]
    rintro ⟨t₀, z₀⟩
    by_cases hnear : Int.fract t₀ ∈ Ioo (1 / 16 : ℝ) (15 / 16)
    · -- Away from integers, `Int.fract t = t - ⌊t₀⌋` on a neighborhood of `t₀`!
      set k : ℤ := ⌊t₀⌋
      have hev : (fun p : ℝ × ℝ => F (Int.fract p.1, p.2)) =ᶠ[𝓝 (t₀, z₀)] (fun p : ℝ × ℝ => F (p.1 - (k : ℝ), p.2)) := by
        have hopen : IsOpen {p : ℝ × ℝ | (k : ℝ) < p.1 ∧ p.1 < (k : ℝ) + 1} :=
          (isOpen_Ioi.preimage continuous_fst).inter (isOpen_Iio.preimage continuous_fst)
        have hmem : (t₀, z₀) ∈ {p : ℝ × ℝ | (k : ℝ) < p.1 ∧ p.1 < (k : ℝ) + 1} := by
          have hf_eq : Int.fract t₀ = t₀ - (k : ℝ) := rfl
          constructor <;> linarith [hnear.1, hnear.2]
        filter_upwards [hopen.mem_nhds hmem] with ⟨t, z⟩ ⟨ht1, ht2⟩
        have hfl : ⌊t⌋ = k := Int.floor_eq_iff.mpr ⟨le_of_lt ht1, ht2⟩
        simp [Int.fract, hfl]
      exact (hF_cd.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)).contDiffAt.congr_of_eventuallyEq hev
    · -- Near an integer, `Int.fract t ∈ [0, 1/8] ∪ [7/8, 1)`, so `F (Int.fract t, z) = 0` on a neighborhood!
      have hev : (fun p : ℝ × ℝ => F (Int.fract p.1, p.2)) =ᶠ[𝓝 (t₀, z₀)] fun _ => (0 : ℝ) := by
        have hopen : IsOpen {p : ℝ × ℝ | |p.1 - t₀| < 1 / 32} :=
          (isOpen_Iio.preimage (continuous_abs.comp (continuous_fst.sub continuous_const)))
        have hmem : (t₀, z₀) ∈ {p : ℝ × ℝ | |p.1 - t₀| < 1 / 32} := by norm_num
        filter_upwards [hopen.mem_nhds hmem] with ⟨t, z⟩ ht
        have hbad : Int.fract t ≤ 1 / 8 ∨ 7 / 8 ≤ Int.fract t := by
          have h0 : Int.fract t₀ ≤ 1 / 16 ∨ 15 / 16 ≤ Int.fract t₀ := by
            simp only [mem_Ioo, not_and_or, not_lt] at hnear; exact hnear
          have hdt : |t - t₀| < 1 / 32 := ht
          rw [abs_lt] at hdt
          rcases h0 with hlo | hhi
          · have hfl0 : (⌊t₀⌋ : ℝ) ≤ t₀ := Int.floor_le t₀
            have hlt0 : t₀ - (⌊t₀⌋ : ℝ) ≤ 1 / 16 := hlo
            rcases lt_or_ge t (⌊t₀⌋ : ℝ) with h1 | h1
            · have hfl : ⌊t⌋ = ⌊t₀⌋ - 1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
              right; simp only [Int.fract, hfl]; push_cast; linarith
            · have hfl : ⌊t⌋ = ⌊t₀⌋ := Int.floor_eq_iff.mpr ⟨h1, by linarith⟩
              left; simp only [Int.fract, hfl]; linarith
          · have hlt0 : 15 / 16 ≤ t₀ - (⌊t₀⌋ : ℝ) := hhi
            have hup0 : t₀ < (⌊t₀⌋ : ℝ) + 1 := Int.lt_floor_add_one t₀
            rcases lt_or_ge t ((⌊t₀⌋ : ℝ) + 1) with h1 | h1
            · have hfl : ⌊t⌋ = ⌊t₀⌋ := Int.floor_eq_iff.mpr ⟨by linarith, h1⟩
              right; simp only [Int.fract, hfl]; linarith
            · have hfl : ⌊t⌋ = ⌊t₀⌋ + 1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
              left; simp only [Int.fract, hfl]; push_cast; linarith
        exact hF_zero (Int.fract t) z hbad
      exact contDiffAt_const.congr_of_eventuallyEq hev
  -- Helper: build a `SmoothTorusFamily` perturbation `V + c • (0, g)` and bound its `frechetDist`!
  have hmk_pert : ∀ (g : ℝ × ℝ × ℝ → ℝ),
      ContDiffOn ℝ ∞ g torusFamilyDom →
      (∀ lam t x, g (lam, t + 1, x) = g (lam, t, x)) →
      (∀ lam t x, g (lam, t, x + 1) = g (lam, t, x)) →
      (∀ lam t x, lam ∉ Icc (0 : ℝ) 1 → g (lam, t, x) = 0) →
      ∀ (K : ℕ), ∃ C > 0, ∀ (c : ℝ) (k : ℕ), k < K →
        ∀ p ∈ torusUnitCube,
          ‖iteratedFDerivWithin ℝ k (fun q => ((0 : ℝ), c * g q)) torusFamilyDom p‖ ≤ |c| * C := by
    intro g hg_cd _ _ _ K
    have hbdd_k : ∀ k : ℕ, ∃ Mk : ℝ, 0 ≤ Mk ∧
        ∀ p ∈ torusUnitCube, ‖iteratedFDerivWithin ℝ k (fun q => ((0 : ℝ), g q)) torusFamilyDom p‖ ≤ Mk := by
      intro k
      have hcd : ContDiffOn ℝ ∞ (fun q => ((0 : ℝ), g q)) torusFamilyDom :=
        contDiffOn_const.prodMk hg_cd
      have hcont : ContinuousOn (iteratedFDerivWithin ℝ k (fun q => ((0 : ℝ), g q)) torusFamilyDom) torusUnitCube :=
        (hcd.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) uniqueDiffOn_torusFamilyDom).mono
          torusUnitCube_subset_dom
      obtain ⟨M, hM⟩ := torusUnitCube_compact.exists_bound_of_continuousOn hcont
      exact ⟨max M 0, le_max_right _ _, fun p hp => le_trans (hM p hp) (le_max_left _ _)⟩
    choose Mf hMf_nn hMf_b using hbdd_k
    let C : ℝ := 1 + ∑ k ∈ Finset.range K, Mf k
    have hC_pos : 0 < C := by
      have : 0 ≤ ∑ k ∈ Finset.range K, Mf k := Finset.sum_nonneg fun k _ => hMf_nn k
      linarith
    refine ⟨C, hC_pos, fun c k hk p hp => ?_⟩
    have hsmul : (fun q => ((0 : ℝ), c * g q)) = c • (fun q => ((0 : ℝ), g q)) := by
      funext q; ext <;> simp
    rw [hsmul, iteratedFDerivWithin_const_smul_apply
      ((contDiffOn_const.prodMk hg_cd).of_le (by exact_mod_cast le_top) p (torusUnitCube_subset_dom hp))
      uniqueDiffOn_torusFamilyDom (torusUnitCube_subset_dom hp),
      norm_smul, Real.norm_eq_abs]
    have hMk_le : Mf k ≤ C := by
      have h1 : Mf k ≤ ∑ j ∈ Finset.range K, Mf j :=
        Finset.single_le_sum (fun j _ => hMf_nn j) (Finset.mem_range.mpr hk)
      linarith
    exact mul_le_mul_of_nonneg_left (le_trans (hMf_b k p hp) hMk_le) (abs_nonneg c)
  -- Step 5: Build the FIRST perturbation direction `g₁(lam, t, z) = β(lam) * V.vt lam t z * J(fract t, z) * ξ₁(fract t)`!
  let G1base : ℝ × ℝ → ℝ := fun p => J p * ξ₁ p.1
  have hG1base_cd : ContDiff ℝ ∞ G1base := hJ_cd.mul (hξ₁_cd.comp contDiff_fst)
  have hG1base_zero : ∀ t z, (t ≤ 1 / 8 ∨ 7 / 8 ≤ t) → G1base (t, z) = 0 := fun t z ht => by
    dsimp only [G1base]
    have hξ0 : ξ₁ t = 0 := hξ₁_supp t (by rcases ht with h1 | h2 <;> rw [ge_iff_le, le_abs] <;> [right; left] <;> linarith)
    rw [hξ0, mul_zero]
  let g₁ : ℝ × ℝ × ℝ → ℝ := fun p =>
    if p.1 ∈ Icc (0 : ℝ) 1 then β_bump p.1 * V.vt p.1 p.2.1 p.2.2 * G1base (Int.fract p.2.1, p.2.2) else 0
  have hg₁_cd : ContDiffOn ℝ ∞ g₁ torusFamilyDom := by
    have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ =>
        β_bump p.1 * V.vt p.1 p.2.1 p.2.2 * G1base (Int.fract p.2.1, p.2.2)) torusFamilyDom :=
      ((hβ_cd.comp contDiff_fst).contDiffOn.mul (contDiff_fst.comp_contDiffOn V.smooth)).mul
        ((hper_ext_cd G1base hG1base_cd hG1base_zero).comp contDiff_snd).contDiffOn
    exact h1.congr fun p hp => by simp only [g₁, hp.1, ↓reduceIte]
  have hg₁_pert : ∀ lam t x, g₁ (lam, t + 1, x) = g₁ (lam, t, x) := fun lam t x => by
    dsimp only [g₁]; rw [Int.fract_add_one]
    by_cases h : lam ∈ Icc (0 : ℝ) 1
    · simp only [h, ↓reduceIte]; unfold SmoothTorusFamily.vt; rw [V.periodic_t]
    · simp only [h, ↓reduceIte]
  have hg₁_perx : ∀ lam t x, g₁ (lam, t, x + 1) = g₁ (lam, t, x) := fun lam t x => by
    dsimp only [g₁]
    by_cases h : lam ∈ Icc (0 : ℝ) 1
    · simp only [h, ↓reduceIte]; unfold SmoothTorusFamily.vt; rw [V.periodic_x]
      dsimp only [G1base]; rw [hJ_perx]
    · simp only [h, ↓reduceIte]
  have hg₁_zero : ∀ lam t x, lam ∉ Icc (0 : ℝ) 1 → g₁ (lam, t, x) = 0 := fun lam t x h => by
    simp only [g₁, h, ↓reduceIte]
  -- Choose `K : ℕ` so the Fréchet tail `∑_{k ≥ K} (1/2)^k < ε' / 4`:
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < ε' / 8 by linarith) (show (1 / 2 : ℝ) < 1 by norm_num)
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := hmk_pert g₁ hg₁_cd hg₁_pert hg₁_perx hg₁_zero K
  -- Step 6: Choose reduced rational `p / q` with `Q < q` and `|δ| < ε' / (8 * C₁)` where `δ = p / q - α`!
  obtain ⟨p, q, hQq, hcop, hpq_close⟩ := exists_reduced_rat_close hα_dio.1 Q (show (0 : ℝ) < ε' / (16 * C₁) by positivity)
  have hq_pos : 0 < q := by omega
  set δ := (p : ℝ) / (q : ℝ) - α
  have hδ_lt : |δ| < ε' / (16 * C₁) := by rwa [show |δ| = |α - (p : ℝ) / (q : ℝ)| by dsimp only [δ]; rw [abs_sub_comm]]
  set M := M_seq q
  have hM_pos : 0 < M := hM q
  set freq : ℝ := 2 * Real.pi * (q : ℝ) * (M : ℝ)
  have hfreq_pos : 0 < freq := by positivity
  -- Step 7: With `q, M, freq` FIXED, build the SECOND perturbation direction
  -- `g₂(lam, t, z) = β(lam) * V.vt lam t z * J(fract t, z) * ξ₂(fract t) * sin(freq * u(fract t, z))`!
  let G2base : ℝ × ℝ → ℝ := fun p => J p * ξ₂ p.1 * Real.sin (freq * uCoord p)
  have hG2base_cd : ContDiff ℝ ∞ G2base :=
    (hJ_cd.mul (hξ₂_cd.comp contDiff_fst)).mul (Real.contDiff_sin.comp (contDiff_const.mul hu_cd))
  have hG2base_zero : ∀ t z, (t ≤ 1 / 8 ∨ 7 / 8 ≤ t) → G2base (t, z) = 0 := fun t z ht => by
    dsimp only [G2base]
    have hξ0 : ξ₂ t = 0 := hξ₂_supp t (by rcases ht with h1 | h2 <;> rw [ge_iff_le, le_abs] <;> [right; left] <;> linarith)
    rw [hξ0, mul_zero, zero_mul]
  let g₂ : ℝ × ℝ × ℝ → ℝ := fun p =>
    if p.1 ∈ Icc (0 : ℝ) 1 then β_bump p.1 * V.vt p.1 p.2.1 p.2.2 * G2base (Int.fract p.2.1, p.2.2) else 0
  have hg₂_cd : ContDiffOn ℝ ∞ g₂ torusFamilyDom := by
    have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ =>
        β_bump p.1 * V.vt p.1 p.2.1 p.2.2 * G2base (Int.fract p.2.1, p.2.2)) torusFamilyDom :=
      ((hβ_cd.comp contDiff_fst).contDiffOn.mul (contDiff_fst.comp_contDiffOn V.smooth)).mul
        ((hper_ext_cd G2base hG2base_cd hG2base_zero).comp contDiff_snd).contDiffOn
    exact h1.congr fun p hp => by simp only [g₂, hp.1, ↓reduceIte]
  have hg₂_pert : ∀ lam t x, g₂ (lam, t + 1, x) = g₂ (lam, t, x) := fun lam t x => by
    dsimp only [g₂]; rw [Int.fract_add_one]
    by_cases h : lam ∈ Icc (0 : ℝ) 1
    · simp only [h, ↓reduceIte]; unfold SmoothTorusFamily.vt; rw [V.periodic_t]
    · simp only [h, ↓reduceIte]
  have hg₂_perx : ∀ lam t x, g₂ (lam, t, x + 1) = g₂ (lam, t, x) := fun lam t x => by
    dsimp only [g₂]
    by_cases h : lam ∈ Icc (0 : ℝ) 1
    · simp only [h, ↓reduceIte]; unfold SmoothTorusFamily.vt; rw [V.periodic_x]
      dsimp only [G2base]; rw [hJ_perx, hu_add]
      have harg : freq * (uCoord (Int.fract t, x) + 1) = freq * uCoord (Int.fract t, x) + ((q * M : ℕ) : ℝ) * (2 * Real.pi) := by
        dsimp only [freq]; push_cast; ring
      rw [harg, Real.sin_add_nat_mul_two_pi]
    · simp only [h, ↓reduceIte]
  have hg₂_zero : ∀ lam t x, lam ∉ Icc (0 : ℝ) 1 → g₂ (lam, t, x) = 0 := fun lam t x h => by
    simp only [g₂, h, ↓reduceIte]
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := hmk_pert g₂ hg₂_cd hg₂_pert hg₂_perx hg₂_zero K
  set b_amp : ℝ := ε' / (16 * C₂)
  have hb_pos : 0 < b_amp := by positivity
  -- Step 8: Define `V_new` and check `dist V_new V < ε'` (hence `V_new ∈ UTorus` and `dist V_new V < ε`)!
  let V_new : SmoothTorusFamily :=
    { vec := fun p => V.vec p + ((0 : ℝ), δ * g₁ p + b_amp * g₂ p)
      smooth := V.smooth.add (contDiffOn_const.prodMk ((contDiffOn_const.mul hg₁_cd).add (contDiffOn_const.mul hg₂_cd)))
      periodic_t := fun lam t x => by simp [V.periodic_t, hg₁_pert, hg₂_pert]
      periodic_x := fun lam t x => by simp [V.periodic_x, hg₁_perx, hg₂_perx]
      zero_outside := fun lam t x h => by simp [V.zero_outside lam t x h, hg₁_zero lam t x h, hg₂_zero lam t x h] }
  have hdist_Vnew : dist V_new V < ε' := by
    change SmoothTorusFamily.frechetDist V_new V < ε'
    unfold SmoothTorusFamily.frechetDist
    let term : ℕ → ℝ := fun k => (1 / 2 : ℝ) ^ k * min 1 (SmoothTorusFamily.ckNorm k V_new V)
    have hsum : Summable term := SmoothTorusFamily.summable_frechetDist V_new V
    rw [← hsum.sum_add_tsum_nat_add K]
    have hck_lt : ∀ k < K, SmoothTorusFamily.ckNorm k V_new V ≤ ε' / 8 := by
      intro k hk
      unfold SmoothTorusFamily.ckNorm
      apply csSup_le (torusUnitCube_nonempty.image _)
      rintro _ ⟨pt, hpt, rfl⟩
      dsimp only
      have hfun : (fun q => V_new.vec q - V.vec q) =
          (fun q => ((0 : ℝ), δ * g₁ q)) + (fun q => ((0 : ℝ), b_amp * g₂ q)) := by
        funext q; ext <;> simp [V_new]
      rw [hfun, iteratedFDerivWithin_add_apply
        ((contDiffOn_const.prodMk (contDiffOn_const.mul hg₁_cd)).of_le (by exact_mod_cast le_top) pt (torusUnitCube_subset_dom hpt))
        ((contDiffOn_const.prodMk (contDiffOn_const.mul hg₂_cd)).of_le (by exact_mod_cast le_top) pt (torusUnitCube_subset_dom hpt))
        uniqueDiffOn_torusFamilyDom (torusUnitCube_subset_dom hpt)]
      have h1 := hC₁ δ k hk pt hpt
      have h2 := hC₂ b_amp k hk pt hpt
      have h1' : |δ| * C₁ < ε' / 16 := by
        have := mul_lt_mul_of_pos_right hδ_lt hC₁_pos
        have heq : ε' / (16 * C₁) * C₁ = ε' / 16 := by field_simp [ne_of_gt hC₁_pos]
        linarith
      have h2' : |b_amp| * C₂ = ε' / 16 := by
        rw [abs_of_pos hb_pos]; dsimp only [b_amp]; field_simp [ne_of_gt hC₂_pos]
      calc ‖_ + _‖ ≤ ‖iteratedFDerivWithin ℝ k (fun q => ((0 : ℝ), δ * g₁ q)) torusFamilyDom pt‖ +
            ‖iteratedFDerivWithin ℝ k (fun q => ((0 : ℝ), b_amp * g₂ q)) torusFamilyDom pt‖ := norm_add_le _ _
        _ ≤ |δ| * C₁ + |b_amp| * C₂ := add_le_add h1 h2
        _ ≤ ε' / 8 := by linarith
    have hhead : ∑ k ∈ Finset.range K, term k ≤ (ε' / 8) * ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      dsimp only [term]
      have hmin : min 1 (SmoothTorusFamily.ckNorm k V_new V) ≤ ε' / 8 :=
        le_trans (min_le_right _ _) (hck_lt k (Finset.mem_range.mp hk))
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
        calc (1 / 2 : ℝ) ^ K * (1 / 2 : ℝ) ^ k * min 1 (SmoothTorusFamily.ckNorm (k + K) V_new V)
            ≤ (1 / 2 : ℝ) ^ K * (1 / 2 : ℝ) ^ k * 1 := by gcongr; exact min_le_left _ _
          _ = (1 / 2 : ℝ) ^ K * (1 / 2 : ℝ) ^ k := mul_one _
      have hgeom : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ K * (1 / 2 : ℝ) ^ k) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      have hts := (hsum.comp_injective (add_left_injective K)).tsum_le_tsum hle hgeom
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hts
      linarith
    nlinarith
  have hVnew_U : V_new ∈ UTorus := hball_U (lt_of_lt_of_le hdist_Vnew (min_le_right _ _))
  -- Step 9: Compute the return lift `P_new` of `V_new` at `lam₀` explicitly via the `u`-ODE!
  -- Consider the `u`-ODE `U'(t) = δ * ξ₁ t + b_amp * ξ₂ t * sin(ω * U t)` on `ℝ × ℝ`:
  let fU : ℝ × ℝ → ℝ := fun pt => δ * ξ₁ pt.1 + b_amp * ξ₂ pt.1 * Real.sin (freq * pt.2)
  have hfU_cd : ContDiff ℝ ∞ fU :=
    (contDiff_const.mul (hξ₁_cd.comp contDiff_fst)).add
      ((contDiff_const.mul (hξ₂_cd.comp contDiff_fst)).mul
        (Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd)))
  -- Bound `fU` and `∂_u fU` globally (since `ξ₁, ξ₂` have compact support!):
  have hξ₁_bdd : ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ t, |ξ₁ t| ≤ M₁ := by
    obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := (3 / 4 - 1 / 8 : ℝ)) (b := 3 / 4 + 1 / 8)).exists_bound_of_continuousOn
      hξ₁_cd.continuous.continuousOn
    refine ⟨max M₁ 0, le_max_right _ _, fun t => ?_⟩
    by_cases ht : |t - 3 / 4| < 1 / 8
    · rw [abs_lt] at ht
      exact le_trans (by simpa [Real.norm_eq_abs] using hM₁ t ⟨by linarith, by linarith⟩) (le_max_left _ _)
    · rw [hξ₁_supp t (not_lt.mp ht), abs_zero]; exact le_max_right _ _
  have hξ₂_bdd : ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ t, |ξ₂ t| ≤ M₂ := by
    obtain ⟨M₂, hM₂⟩ := (isCompact_Icc (a := (1 / 4 - 1 / 8 : ℝ)) (b := 1 / 4 + 1 / 8)).exists_bound_of_continuousOn
      hξ₂_cd.continuous.continuousOn
    refine ⟨max M₂ 0, le_max_right _ _, fun t => ?_⟩
    by_cases ht : |t - 1 / 4| < 1 / 8
    · rw [abs_lt] at ht
      exact le_trans (by simpa [Real.norm_eq_abs] using hM₂ t ⟨by linarith, by linarith⟩) (le_max_left _ _)
    · rw [hξ₂_supp t (not_lt.mp ht), abs_zero]; exact le_max_right _ _
  obtain ⟨M₁, hM₁_nn, hM₁⟩ := hξ₁_bdd
  obtain ⟨M₂, hM₂_nn, hM₂⟩ := hξ₂_bdd
  let MU : NNReal := ⟨|δ| * M₁ + b_amp * M₂, by positivity⟩
  let KU : NNReal := ⟨b_amp * M₂ * freq, by positivity⟩
  have hfU_bdd : ∀ t u, ‖fU (t, u)‖ ≤ MU := fun t u => by
    rw [Real.norm_eq_abs]; dsimp only [fU, MU]
    calc |δ * ξ₁ t + b_amp * ξ₂ t * Real.sin (freq * u)|
        ≤ |δ * ξ₁ t| + |b_amp * ξ₂ t * Real.sin (freq * u)| := abs_add_le _ _
      _ = |δ| * |ξ₁ t| + b_amp * |ξ₂ t| * |Real.sin (freq * u)| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos hb_pos]
      _ ≤ |δ| * M₁ + b_amp * M₂ * 1 := add_le_add
          (mul_le_mul_of_nonneg_left (hM₁ t) (abs_nonneg _))
          (mul_le_mul (mul_le_mul_of_nonneg_left (hM₂ t) (le_of_lt hb_pos)) (Real.abs_sin_le_one _)
            (abs_nonneg _) (by positivity))
      _ = |δ| * M₁ + b_amp * M₂ := by ring
  have hfU_lip : ∀ t, LipschitzWith KU (fun u => fU (t, u)) := fun t => by
    refine lipschitzWith_of_nnNorm_deriv_le (fun u => ((hfU_cd.differentiable (by simp)).comp
        (differentiable_const t |>.prodMk differentiable_id)).differentiableAt) (fun u => ?_)
    have hd : HasDerivAt (fun v => fU (t, v)) (b_amp * ξ₂ t * (Real.cos (freq * u) * freq)) u := by
      have h1 : HasDerivAt (fun v : ℝ => freq * v) freq u := by simpa using (hasDerivAt_id u).const_mul freq
      have h2 := ((Real.hasDerivAt_sin (freq * u)).comp u h1).const_mul (b_amp * ξ₂ t)
      simpa [fU] using h2.const_add (δ * ξ₁ t)
    rw [hd.deriv]; change ‖b_amp * ξ₂ t * (Real.cos (freq * u) * freq)‖ ≤ (KU : ℝ)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos hb_pos, abs_of_pos hfreq_pos]
    change b_amp * |ξ₂ t| * (|Real.cos (freq * u)| * freq) ≤ b_amp * M₂ * freq
    have hcos := Real.abs_cos_le_one (freq * u)
    have h1 : b_amp * |ξ₂ t| ≤ b_amp * M₂ := mul_le_mul_of_nonneg_left (hM₂ t) (le_of_lt hb_pos)
    have h2 : |Real.cos (freq * u)| * freq ≤ freq := by nlinarith [hfreq_pos]
    have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
    linarith
  have hfU_per : ∀ t u, fU (t, u + 1) = fU (t, u) := fun t u => by
    dsimp only [fU]
    have harg : freq * (u + 1) = freq * u + ((q * M : ℕ) : ℝ) * (2 * Real.pi) := by
      dsimp only [freq]; push_cast; ring
    rw [harg, Real.sin_add_nat_mul_two_pi]
  let Uflow : ℝ → ℝ → ℝ := odeFlow fU
  -- Show `z(t) = Φ(t, hInv (Uflow t (h x₀)))` solves the `V_new` ODE at `lam₀` on `[0, 1]`!
  have hPnew_eq : ∀ x₀ : ℝ, torusReturnLift V_new lam₀ x₀ = hInv (Uflow 1 (h x₀) + α) := by
    intro x₀
    let z : ℝ → ℝ := fun t => Φ t (hInv (Uflow t (h x₀)))
    have hU_spec := odeFlow_spec hfU_cd.continuous hfU_bdd hfU_lip (h x₀)
    have hz0 : z 0 = x₀ := by
      dsimp only [z, Uflow, Φ]; rw [hU_spec.1, hh_left, (odeFlow_spec hf_cd.continuous hMf_bdd hKf_lip x₀).1]
    have hz1 : z 1 = hInv (Uflow 1 (h x₀) + α) := by
      dsimp only [z]
      have hP0_1 : Φ 1 (hInv (Uflow 1 (h x₀))) = P₀ (hInv (Uflow 1 (h x₀))) :=
        (hP₀_spec.2.1 _).symm
      rw [hP0_1]
      exact (strictMono_of_deriv_pos hh_sm.2.2).injective (by rw [hh_right, hh_conj, hh_right])
    have hzd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt z (V_new.vx lam₀ t (z t) / V_new.vt lam₀ t (z t)) t := by
      intro t ht
      -- Chain rule for `z(t) = Φ(t, hInv (Uflow t (h x₀)))`:
      set u := Uflow t (h x₀)
      set y := hInv u
      have hΦ_fd : HasFDerivAt (fun p : ℝ × ℝ => Φ p.1 p.2)
          ((torusSlope V lam₀ (t, Φ t y)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
           (dΦx (t, y)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (t, y) := by
        have h1 := (hΦ_cd.differentiable (by simp)).differentiableAt (x := (t, y)) |>.hasFDerivAt
        have heq : fderiv ℝ (fun p : ℝ × ℝ => Φ p.1 p.2) (t, y) =
            (torusSlope V lam₀ (t, Φ t y)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (dΦx (t, y)) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
          apply ContinuousLinearMap.ext; rintro ⟨v1, v2⟩
          have hdt : fderiv ℝ (fun p : ℝ × ℝ => Φ p.1 p.2) (t, y) (1, 0) = torusSlope V lam₀ (t, Φ t y) := by
            have hp1 : HasDerivAt (fun s : ℝ => (s, y)) ((1 : ℝ), (0 : ℝ)) t :=
              (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
            have hd := h1.comp_hasDerivAt t hp1
            exact hd.unique ((odeFlow_spec hf_cd.continuous hMf_bdd hKf_lip y).2 t)
          have hdx : fderiv ℝ (fun p : ℝ × ℝ => Φ p.1 p.2) (t, y) (0, 1) = dΦx (t, y) := by
            have hp2 : HasDerivAt (fun w : ℝ => (t, w)) ((0 : ℝ), (1 : ℝ)) y :=
              (hasDerivAt_const y t).prodMk (hasDerivAt_id y)
            have hd := h1.comp_hasDerivAt y hp2
            exact hd.unique ((hΦ_cd.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) |>.differentiableAt.hasDerivAt)
          have hlin : (v1, v2) = v1 • ((1 : ℝ), (0 : ℝ)) + v2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
          rw [hlin, map_add, map_smul, map_smul, hdt, hdx]; simp [smul_eq_mul, mul_comm]
        rwa [heq] at h1
      have hInv_d : HasDerivAt hInv (deriv h y)⁻¹ u := by
        have hd1 : HasDerivAt h (deriv h y) y := (hh_sm.1.differentiable (by simp)).differentiableAt.hasDerivAt
        have hd2 : HasDerivAt hInv (deriv hInv u) u := (hhInv_sm.1.differentiable (by simp)).differentiableAt.hasDerivAt
        have hcomp := hd1.comp u hd2
        have hid : h ∘ hInv = id := funext hh_right
        rw [hid] at hcomp
        have heq : deriv h y * deriv hInv u = 1 := hcomp.unique (hasDerivAt_id u)
        have hinv_eq : deriv hInv u = (deriv h y)⁻¹ := eq_inv_of_mul_eq_one_right heq
        rwa [← hinv_eq]
      have hpath : HasDerivAt (fun s => (s, hInv (Uflow s (h x₀)))) (1, (deriv h y)⁻¹ * fU (t, u)) t :=
        (hasDerivAt_id t).prodMk (hInv_d.comp t (hU_spec.2 t))
      have hcomp := hΦ_fd.comp_hasDerivAt t hpath
      -- Simplify the derivative to `V_new.vx lam₀ t (z t) / V_new.vt lam₀ t (z t)`!
      have hvt_eq : V_new.vt lam₀ t (z t) = V.vt lam₀ t (z t) := by
        simp [SmoothTorusFamily.vt, V_new]
      have hvt_ne : V.vt lam₀ t (z t) ≠ 0 := ne_of_gt (hV.1 lam₀ hlam₀_Icc t (z t))
      have hΨ_zt : Ψ t (z t) = y := hΨ_left t y
      have hu_zt : uCoord (t, z t) = u := by dsimp only [uCoord]; rw [hΨ_zt, hh_right]
      have hJ_zt : J (t, z t) = dΦx (t, y) * (deriv h y)⁻¹ := by
        dsimp only [J]; rw [hΨ_zt, div_eq_mul_inv]
      have hfract_eq : G1base (Int.fract t, z t) = G1base (t, z t) ∧
          G2base (Int.fract t, z t) = G2base (t, z t) := by
        rcases eq_or_lt_of_le ht.2 with rfl | ht_lt1
        · simp only [Int.fract_one]
          exact ⟨by rw [hG1base_zero 0 (z 1) (Or.inl (by norm_num)), hG1base_zero 1 (z 1) (Or.inr (by norm_num))],
                 by rw [hG2base_zero 0 (z 1) (Or.inl (by norm_num)), hG2base_zero 1 (z 1) (Or.inr (by norm_num))]⟩
        · have hfl : ⌊t⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using ht.1, by simpa using ht_lt1⟩
          have hfr : Int.fract t = t := by simp [Int.fract, hfl]
          rw [hfr]; exact ⟨rfl, rfl⟩
      have hslope_eq : V_new.vx lam₀ t (z t) / V_new.vt lam₀ t (z t) =
          torusSlope V lam₀ (t, z t) + J (t, z t) * fU (t, u) := by
        rw [hvt_eq]
        have hvx_eq : V_new.vx lam₀ t (z t) =
            V.vx lam₀ t (z t) + (δ * g₁ (lam₀, t, z t) + b_amp * g₂ (lam₀, t, z t)) := rfl
        rw [hvx_eq]
        simp only [g₁, g₂, hlam₀_Icc, ↓reduceIte, hβ_one, one_mul, hfract_eq.1, hfract_eq.2]
        dsimp only [G1base, G2base, torusSlope, fU]
        rw [hu_zt]
        field_simp [hvt_ne]
      rw [hslope_eq, hJ_zt]
      refine hcomp.congr_deriv ?_
      change torusSlope V lam₀ (t, Φ t y) * 1 + dΦx (t, y) * ((deriv h y)⁻¹ * fU (t, u)) =
        torusSlope V lam₀ (t, z t) + dΦx (t, y) * (deriv h y)⁻¹ * fU (t, u)
      dsimp only [z, y, u]; ring
    -- By uniqueness of the return lift of `V_new` at `lam₀`:
    have hVnew_ret := (torusReturnLift_spec hVnew_U.1 hlam₀_Icc).1 x₀
    obtain ⟨w, hw0, hw1, hwd⟩ := hVnew_ret
    obtain ⟨hcdN, _, _, MN, KN, hMN, hKN⟩ := torusSlope_props hVnew_U.1 hlam₀_Icc
    have heq1 := odeFlow_eq_of_Icc hcdN.continuous hMN hKN hz0 hzd 1 ⟨zero_le_one, le_rfl⟩
    have heq2 := odeFlow_eq_of_Icc hcdN.continuous hMN hKN hw0 hwd 1 ⟨zero_le_one, le_rfl⟩
    rw [← hw1, heq2, ← heq1, hz1]
  -- Step 10: Verify `HasHyperbolicOrbitsOfPeriod V_new lam₀ q M` at the points `x_k = hInv (k / (2 * q * M))`!
  -- First compute `Uflow 1 (u_k) = u_k + δ` and `deriv (Uflow 1) (u_k) = exp ((-1)^k * b_amp * ω)`!
  let uPt : ℕ → ℝ := fun k => (k : ℝ) / (2 * (q : ℝ) * (M : ℝ))
  have hU_pt : ∀ k : ℕ, Uflow 1 (uPt k) = uPt k + δ := by
    intro k
    -- On `[0, 1]`, `y(t) = uPt k + δ * ∫ s in 0..t, ξ₁ s` solves `y'(t) = fU(t, y(t))`!
    -- Indeed: for `t ≤ 1/2`, `ξ₁ = 0` so `y(t) = uPt k` and `sin(ω * uPt k) = 0`;
    -- for `t ≥ 1/2`, `ξ₂ = 0` so `fU(t, y(t)) = δ * ξ₁ t = y'(t)`!!
    let y : ℝ → ℝ := fun t => uPt k + δ * ∫ s in (0 : ℝ)..t, ξ₁ s
    have hy0 : y 0 = uPt k := by simp [y]
    have hy_half : ∀ t ≤ (1 / 2 : ℝ), y t = uPt k := fun t ht => by
      dsimp only [y]
      have h0 : ∀ s ∈ uIcc (0 : ℝ) t, ξ₁ s = 0 := fun s hs => by
        apply hξ₁_supp s
        have hs_le : s ≤ 1 / 2 := by
          rcases le_total 0 t with h | h
          · rw [uIcc_of_le h] at hs; linarith [hs.2]
          · rw [uIcc_of_ge h] at hs; linarith [hs.2]
        rw [ge_iff_le, le_abs]; right; linarith
      rw [intervalIntegral.integral_congr h0]; simp
    have hyd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y (fU (t, y t)) t := by
      intro t _
      have hd1 : HasDerivAt y (δ * ξ₁ t) t := by
        have h := intervalIntegral.integral_hasDerivAt_right
          (hξ₁_cd.continuous.intervalIntegrable (μ := MeasureTheory.volume) 0 t)
          (hξ₁_cd.continuous.stronglyMeasurableAtFilter _ _) hξ₁_cd.continuous.continuousAt
        simpa [y] using (h.const_mul δ).const_add (uPt k)
      have hfU_eq : fU (t, y t) = δ * ξ₁ t := by
        dsimp only [fU]
        rcases le_or_gt t (1 / 2 : ℝ) with ht | ht
        · rw [hy_half t ht]
          have harg : freq * uPt k = (k : ℝ) * Real.pi := by
            dsimp only [freq, uPt]; field_simp [ne_of_gt (Nat.cast_pos.mpr hq_pos), ne_of_gt (Nat.cast_pos.mpr hM_pos)]
          rw [harg, Real.sin_nat_mul_pi, mul_zero, add_zero]
        · have hξ₂0 : ξ₂ t = 0 := hξ₂_supp t (by rw [ge_iff_le, le_abs]; left; linarith)
          rw [hξ₂0, mul_zero, zero_mul, add_zero]
      rwa [hfU_eq]
    have heq := odeFlow_eq_of_Icc hfU_cd.continuous hfU_bdd hfU_lip hy0 hyd 1 ⟨zero_le_one, le_rfl⟩
    dsimp only [Uflow]; rw [← heq]
    dsimp only [y]
    have hint1 : ∫ s in (0 : ℝ)..1, ξ₁ s = 1 := by
      have h1 : ∫ s in (0 : ℝ)..(3 / 4 - 1 / 8), ξ₁ s = 0 := by
        rw [intervalIntegral.integral_congr (fun s hs => hξ₁_supp s (by
          rw [uIcc_of_le (by norm_num)] at hs; rw [ge_iff_le, le_abs]; right; linarith [hs.2]))]; simp
      have h2 : ∫ s in (3 / 4 + 1 / 8 : ℝ)..1, ξ₁ s = 0 := by
        rw [intervalIntegral.integral_congr (fun s hs => hξ₁_supp s (by
          rw [uIcc_of_le (by norm_num)] at hs; rw [ge_iff_le, le_abs]; left; linarith [hs.1]))]; simp
      have hs1 := intervalIntegral.integral_add_adjacent_intervals
        (hξ₁_cd.continuous.intervalIntegrable (μ := MeasureTheory.volume) 0 (3 / 4 - 1 / 8))
        (hξ₁_cd.continuous.intervalIntegrable (μ := MeasureTheory.volume) (3 / 4 - 1 / 8) (3 / 4 + 1 / 8))
      have hs2 := intervalIntegral.integral_add_adjacent_intervals
        (hξ₁_cd.continuous.intervalIntegrable (μ := MeasureTheory.volume) 0 (3 / 4 + 1 / 8))
        (hξ₁_cd.continuous.intervalIntegrable (μ := MeasureTheory.volume) (3 / 4 + 1 / 8) 1)
      linarith [hξ₁_int]
    rw [hint1, mul_one]
  have hU_deriv : ∀ k : ℕ, deriv (Uflow 1) (uPt k) = Real.exp ((-1 : ℝ) ^ k * (b_amp * freq)) := by
    intro k
    rw [(odeFlow_hasDerivAt_x (hfU_cd.of_le (by simp)) hfU_bdd hfU_lip 1 (uPt k)).deriv]
    congr 1
    -- For every `s ∈ [0, 1]`, `deriv (fun u => fU (s, u)) (Uflow s (uPt k)) = b_amp * ξ₂ s * freq * (-1)^k`!
    have hintegrand : ∀ s ∈ uIcc (0 : ℝ) 1,
        deriv (fun u => fU (s, u)) (Uflow s (uPt k)) = ((-1 : ℝ) ^ k * (b_amp * freq)) * ξ₂ s := by
      intro s hs
      have hd : HasDerivAt (fun u => fU (s, u)) (b_amp * ξ₂ s * (Real.cos (freq * Uflow s (uPt k)) * freq))
          (Uflow s (uPt k)) := by
        have h1 : HasDerivAt (fun v : ℝ => freq * v) freq (Uflow s (uPt k)) := by
          simpa using (hasDerivAt_id _).const_mul freq
        simpa [fU] using (((Real.hasDerivAt_sin _).comp _ h1).const_mul (b_amp * ξ₂ s)).const_add (δ * ξ₁ s)
      rw [hd.deriv]
      rcases le_or_gt s (1 / 2 : ℝ) with hs_le | hs_gt
      · -- On `[0, 1/2]`, `Uflow s (uPt k) = uPt k`!
        have hUs : Uflow s (uPt k) = uPt k := by
          let y : ℝ → ℝ := fun t => uPt k + δ * ∫ r in (0 : ℝ)..t, ξ₁ r
          have hy0 : y 0 = uPt k := by simp [y]
          have hy_half : ∀ t ≤ (1 / 2 : ℝ), y t = uPt k := fun t ht => by
            dsimp only [y]
            have h0 : ∀ r ∈ uIcc (0 : ℝ) t, ξ₁ r = 0 := fun r hr => hξ₁_supp r (by
              have hr_le : r ≤ 1 / 2 := by
                rcases le_total 0 t with h | h
                · rw [uIcc_of_le h] at hr; linarith [hr.2]
                · rw [uIcc_of_ge h] at hr; linarith [hr.2]
              rw [ge_iff_le, le_abs]; right; linarith)
            rw [intervalIntegral.integral_congr h0]; simp
          have hyd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y (fU (t, y t)) t := by
            intro t _
            have hd1 : HasDerivAt y (δ * ξ₁ t) t := by
              have h := intervalIntegral.integral_hasDerivAt_right
                (hξ₁_cd.continuous.intervalIntegrable (μ := MeasureTheory.volume) 0 t)
                (hξ₁_cd.continuous.stronglyMeasurableAtFilter _ _) hξ₁_cd.continuous.continuousAt
              simpa [y] using (h.const_mul δ).const_add (uPt k)
            have hfU_eq : fU (t, y t) = δ * ξ₁ t := by
              dsimp only [fU]
              rcases le_or_gt t (1 / 2 : ℝ) with ht | ht
              · rw [hy_half t ht]
                have harg : freq * uPt k = (k : ℝ) * Real.pi := by
                  dsimp only [freq, uPt]; field_simp [ne_of_gt (Nat.cast_pos.mpr hq_pos), ne_of_gt (Nat.cast_pos.mpr hM_pos)]
                rw [harg, Real.sin_nat_mul_pi, mul_zero, add_zero]
              · rw [hξ₂_supp t (by rw [ge_iff_le, le_abs]; left; linarith), mul_zero, zero_mul, add_zero]
            rwa [hfU_eq]
          rw [uIcc_of_le zero_le_one] at hs
          dsimp only [Uflow]; rw [← odeFlow_eq_of_Icc hfU_cd.continuous hfU_bdd hfU_lip hy0 hyd s hs, hy_half s hs_le]
        rw [hUs]
        have harg : freq * uPt k = (k : ℝ) * Real.pi := by
          dsimp only [freq, uPt]; field_simp [ne_of_gt (Nat.cast_pos.mpr hq_pos), ne_of_gt (Nat.cast_pos.mpr hM_pos)]
        rw [harg, Real.cos_nat_mul_pi]; ring
      · rw [hξ₂_supp s (by rw [ge_iff_le, le_abs]; left; linarith)]; ring
    rw [intervalIntegral.integral_congr hintegrand, intervalIntegral.integral_const_mul]
    have hint2 : ∫ s in (0 : ℝ)..1, ξ₂ s = 1 := by
      have h1 : ∫ s in (0 : ℝ)..(1 / 4 - 1 / 8), ξ₂ s = 0 := by
        rw [intervalIntegral.integral_congr (fun s hs => hξ₂_supp s (by
          rw [uIcc_of_le (by norm_num)] at hs; rw [ge_iff_le, le_abs]; right; linarith [hs.2]))]; simp
      have h2 : ∫ s in (1 / 4 + 1 / 8 : ℝ)..1, ξ₂ s = 0 := by
        rw [intervalIntegral.integral_congr (fun s hs => hξ₂_supp s (by
          rw [uIcc_of_le (by norm_num)] at hs; rw [ge_iff_le, le_abs]; left; linarith [hs.1]))]; simp
      have hs1 := intervalIntegral.integral_add_adjacent_intervals
        (hξ₂_cd.continuous.intervalIntegrable (μ := MeasureTheory.volume) 0 (1 / 4 - 1 / 8))
        (hξ₂_cd.continuous.intervalIntegrable (μ := MeasureTheory.volume) (1 / 4 - 1 / 8) (1 / 4 + 1 / 8))
      have hs2 := intervalIntegral.integral_add_adjacent_intervals
        (hξ₂_cd.continuous.intervalIntegrable (μ := MeasureTheory.volume) 0 (1 / 4 + 1 / 8))
        (hξ₂_cd.continuous.intervalIntegrable (μ := MeasureTheory.volume) (1 / 4 + 1 / 8) 1)
      linarith [hξ₂_int]
    rw [hint2, mul_one]
  -- Compute iterates and derivatives of `P_new = torusReturnLift V_new lam₀` at `xPt k = hInv (uPt k)`!
  set P_new := torusReturnLift V_new lam₀
  let g_new : ℝ → ℝ := fun u => Uflow 1 u + α
  have hPnew_conj : ∀ x, h (P_new x) = g_new (h x) := fun x => by
    dsimp only [P_new, g_new]; rw [hPnew_eq x, hh_right]
  have hPnew_iter_conj : ∀ (j : ℕ) (x : ℝ), h (P_new^[j] x) = g_new^[j] (h x) := by
    intro j
    induction j with
    | zero => intro x; simp
    | succ j ih =>
      intro x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hPnew_conj, ih]
  have hgnew_per_step : ∀ u : ℝ, g_new (u + (p : ℝ) / (q : ℝ)) = g_new u + (p : ℝ) / (q : ℝ) := by
    intro u
    -- Wait: `fU(t, u + p/q) = fU(t, u)` because `freq * (p / q) = 2 * π * M * p ∈ 2πℤ`!
    have hfU_pq : ∀ t v, fU (t, v + (p : ℝ) / (q : ℝ)) = fU (t, v) := fun t v => by
      dsimp only [fU]
      have harg : freq * (v + (p : ℝ) / (q : ℝ)) = freq * v + ((p * (M : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
        dsimp only [freq]; push_cast; field_simp [ne_of_gt (Nat.cast_pos.mpr hq_pos)]
      rw [harg, Real.sin_add_int_mul_two_pi]
    have hU_pq : Uflow 1 (u + (p : ℝ) / (q : ℝ)) = Uflow 1 u + (p : ℝ) / (q : ℝ) := by
      have hspec := odeFlow_spec hfU_cd.continuous hfU_bdd hfU_lip u
      symm
      refine odeFlow_eq_of_hasDerivAt hfU_cd.continuous hfU_bdd hfU_lip
        (y := fun s => Uflow s u + (p : ℝ) / (q : ℝ)) (by dsimp only [Uflow]; rw [hspec.1]) (fun s => ?_) 1
      simpa [hfU_pq] using (hspec.2 s).add_const ((p : ℝ) / (q : ℝ))
    dsimp only [g_new]; rw [hU_pq]; ring
  have hgnew_iter : ∀ (k j : ℕ), g_new^[j] (uPt k) = uPt k + (j : ℝ) * ((p : ℝ) / (q : ℝ)) := by
    intro k j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih]
      have hstep : ∀ (n : ℕ) (v : ℝ), g_new (v + (n : ℝ) * ((p : ℝ) / (q : ℝ))) =
          g_new v + (n : ℝ) * ((p : ℝ) / (q : ℝ)) := fun n => by
        induction n with
        | zero => intro v; simp
        | succ n ihn =>
          intro v
          have hrew : v + ((n + 1 : ℕ) : ℝ) * ((p : ℝ) / (q : ℝ)) =
              (v + (n : ℝ) * ((p : ℝ) / (q : ℝ))) + (p : ℝ) / (q : ℝ) := by push_cast; ring
          rw [hrew, hgnew_per_step, ihn]; push_cast; ring
      rw [hstep j (uPt k)]
      have hg0 : g_new (uPt k) = uPt k + (p : ℝ) / (q : ℝ) := by
        dsimp only [g_new]; rw [hU_pt k]; dsimp only [δ]; ring
      rw [hg0]; push_cast; ring
  have hgnew_deriv_iter : ∀ (k : ℕ),
      deriv (g_new^[q]) (uPt k) = Real.exp ((-1 : ℝ) ^ k * (q : ℝ) * (b_amp * freq)) := by
    intro k
    have hg_cd : ContDiff ℝ ∞ g_new :=
      ((odeFlow_contDiff_infty hfU_cd hfU_bdd hfU_lip).comp (contDiff_const.prodMk contDiff_id)).add contDiff_const
    have hd_shift : ∀ (j : ℕ), deriv g_new (uPt k + (j : ℝ) * ((p : ℝ) / (q : ℝ))) =
        Real.exp ((-1 : ℝ) ^ k * (b_amp * freq)) := by
      intro j
      have hstep : ∀ (n : ℕ) (v : ℝ), g_new (v + (n : ℝ) * ((p : ℝ) / (q : ℝ))) =
          g_new v + (n : ℝ) * ((p : ℝ) / (q : ℝ)) := fun n => by
        induction n with
        | zero => intro v; simp
        | succ n ihn =>
          intro v
          have hrew : v + ((n + 1 : ℕ) : ℝ) * ((p : ℝ) / (q : ℝ)) =
              (v + (n : ℝ) * ((p : ℝ) / (q : ℝ))) + (p : ℝ) / (q : ℝ) := by push_cast; ring
          rw [hrew, hgnew_per_step, ihn]; push_cast; ring
      have heq : (fun v => g_new (v + (j : ℝ) * ((p : ℝ) / (q : ℝ)))) =
          fun v => g_new v + (j : ℝ) * ((p : ℝ) / (q : ℝ)) := funext (hstep j)
      have hd1 := deriv_comp_add_const g_new ((j : ℝ) * ((p : ℝ) / (q : ℝ))) (uPt k)
      rw [heq, deriv_add_const] at hd1
      rw [← hd1]; dsimp only [g_new]; rw [deriv_add_const, hU_deriv k]
    have hind : ∀ j : ℕ, deriv (g_new^[j]) (uPt k) = (Real.exp ((-1 : ℝ) ^ k * (b_amp * freq))) ^ j := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Function.iterate_succ']
        have h1 : HasDerivAt g_new (deriv g_new (g_new^[j] (uPt k))) (g_new^[j] (uPt k)) :=
          (hg_cd.differentiable (by simp)).differentiableAt.hasDerivAt
        have h2 : HasDerivAt (g_new^[j]) (deriv (g_new^[j]) (uPt k)) (uPt k) :=
          ((contDiff_iterate_self hg_cd j).differentiable (by simp)).differentiableAt.hasDerivAt
        rw [(h1.comp (uPt k) h2).deriv, hgnew_iter k j, hd_shift j, ih, pow_succ']
    rw [hind q, ← Real.exp_natCast_mul]; congr 1; ring
  have hPnew_deriv : ∀ k : ℕ,
      deriv (P_new^[q]) (hInv (uPt k)) = Real.exp ((-1 : ℝ) ^ k * (q : ℝ) * (b_amp * freq)) := by
    intro k
    have hPnew_sm : IsSmoothCircleDiffeoLift P_new := (torusReturnLift_spec hVnew_U.1 hlam₀_Icc).2.2.1
    have h1 : (fun x => h (P_new^[q] x)) = fun x => g_new^[q] (h x) := funext (hPnew_iter_conj q)
    have hdl : HasDerivAt (fun x => h (P_new^[q] x))
        (deriv h (P_new^[q] (hInv (uPt k))) * deriv (P_new^[q]) (hInv (uPt k))) (hInv (uPt k)) :=
      ((hh_sm.1.differentiable (by simp)).differentiableAt.hasDerivAt).comp _
        (((contDiff_iterate_self hPnew_sm.1 q).differentiable (by simp)).differentiableAt.hasDerivAt)
    have hg_cd : ContDiff ℝ ∞ g_new :=
      ((odeFlow_contDiff_infty hfU_cd hfU_bdd hfU_lip).comp (contDiff_const.prodMk contDiff_id)).add contDiff_const
    have hdr : HasDerivAt (fun x => g_new^[q] (h x))
        (deriv (g_new^[q]) (h (hInv (uPt k))) * deriv h (hInv (uPt k))) (hInv (uPt k)) :=
      (((contDiff_iterate_self hg_cd q).differentiable (by simp)).differentiableAt.hasDerivAt).comp _
        ((hh_sm.1.differentiable (by simp)).differentiableAt.hasDerivAt)
    rw [h1] at hdl
    have heq := hdl.unique hdr
    rw [hh_right] at heq
    -- Since `h (P_new^[q] (hInv (uPt k))) = uPt k + p`, `P_new^[q] (hInv (uPt k)) = hInv (uPt k) + p`,
    -- so `deriv h (P_new^[q] (hInv (uPt k))) = deriv h (hInv (uPt k))`!
    have hfix_q : P_new^[q] (hInv (uPt k)) = hInv (uPt k) + (p : ℝ) := by
      have h_int : ∀ (y : ℝ) (m : ℤ), hInv (y + m) = hInv y + m := fun y m => by
        induction m using Int.induction_on with
        | zero => simp
        | succ n ih => rw [Int.cast_add, Int.cast_one, ← add_assoc, hhInv_sm.2.1, ih]; ring
        | pred n ih =>
          have hs := hhInv_sm.2.1 (y + (-(n : ℝ) - 1))
          have ha : y + (-(n : ℝ) - 1) + 1 = y + (↑(-(n : ℤ)) : ℝ) := by push_cast; ring
          have hb : y + (↑(-(n : ℤ) - 1) : ℝ) = y + (-(n : ℝ) - 1) := by push_cast; ring
          have h1 : hInv (y + (↑(-(n : ℤ) - 1) : ℝ)) + 1 = hInv (y + (↑(-(n : ℤ)) : ℝ)) := by rw [hb, ← hs, ha]
          push_cast at h1 ih ⊢; linarith
      have h2 := hPnew_iter_conj q (hInv (uPt k))
      rw [hh_right, hgnew_iter k q, mul_div_cancel₀ _ (ne_of_gt (Nat.cast_pos.mpr hq_pos))] at h2
      have h3 := congrArg hInv h2
      rw [hh_left, h_int] at h3
      exact h3
    have hd_per : deriv h (hInv (uPt k) + (p : ℝ)) = deriv h (hInv (uPt k)) := by
      have hstep : ∀ y, deriv h (y + 1) = deriv h y := fun y => by
        have h2 := deriv_comp_add_const h 1 y
        rw [show (fun z => h (z + 1)) = fun z => h z + 1 from funext hh_sm.2.1, deriv_add_const] at h2
        exact h2.symm
      have hgen : ∀ m : ℤ, deriv h (hInv (uPt k) + (m : ℝ)) = deriv h (hInv (uPt k)) := fun m => by
        induction m using Int.induction_on with
        | zero => simp
        | succ n ih => rw [Int.cast_add, Int.cast_one, ← add_assoc, hstep, ih]
        | pred n ih =>
          have hs := hstep (hInv (uPt k) + (-(n : ℝ) - 1))
          have ha : hInv (uPt k) + (-(n : ℝ) - 1) + 1 = hInv (uPt k) + (↑(-(n : ℤ)) : ℝ) := by push_cast; ring
          have hb : hInv (uPt k) + (↑(-(n : ℤ) - 1) : ℝ) = hInv (uPt k) + (-(n : ℝ) - 1) := by push_cast; ring
          rw [hb, ← hs, ha, ih]
      exact hgen p
    rw [hfix_q, hd_per] at heq
    have hdh_ne : deriv h (hInv (uPt k)) ≠ 0 := ne_of_gt (hh_sm.2.2 _)
    have hres : deriv (P_new^[q]) (hInv (uPt k)) = deriv (g_new^[q]) (uPt k) :=
      mul_left_cancel₀ hdh_ne (by linarith)
    rw [hres, hgnew_deriv_iter k]
  -- Exact least period `q` and orbit distinctness of `hInv (uPt k)` (same arithmetic as `Sec4CirclePert`!):
  have h_add_int : ∀ (x : ℝ) (m : ℤ), h (x + m) = h x + m := fun x m => by
    induction m using Int.induction_on with
    | zero => simp
    | succ n ih => rw [Int.cast_add, Int.cast_one, ← add_assoc, hh_sm.2.1, ih]; ring
    | pred n ih =>
      have hs := hh_sm.2.1 (x + (-(n : ℝ) - 1))
      have ha : x + (-(n : ℝ) - 1) + 1 = x + (↑(-(n : ℤ)) : ℝ) := by push_cast; ring
      have hb : x + (↑(-(n : ℤ) - 1) : ℝ) = x + (-(n : ℝ) - 1) := by push_cast; ring
      have h1 : h (x + (↑(-(n : ℤ) - 1) : ℝ)) + 1 = h (x + (↑(-(n : ℤ)) : ℝ)) := by rw [hb, ← hs, ha]
      push_cast at h1 ih ⊢; linarith
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
  have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have hleast : ∀ k : ℕ, HasLeastSectionPeriod P_new q (hInv (uPt k)) := by
    intro k
    refine ⟨hq_pos, ⟨p, ?_⟩, fun j hj0 hjq m hm => ?_⟩
    · apply (strictMono_of_deriv_pos hh_sm.2.2).injective
      rw [hPnew_iter_conj q, hh_right, hgnew_iter k q, h_add_int, hh_right]
      field_simp [ne_of_gt hqR]
    · have hm' := congrArg h hm
      rw [hPnew_iter_conj j, hh_right, hgnew_iter k j, h_add_int, hh_right] at hm'
      have hjp : (j : ℝ) * ((p : ℝ) / (q : ℝ)) = (m : ℝ) := by linarith
      have hint : (j : ℤ) * p = (m : ℤ) * (q : ℤ) := by
        have hmul_q : (j : ℝ) * (p : ℝ) = (m : ℝ) * (q : ℝ) := by
          have h1 : ((j : ℝ) * (p : ℝ)) / (q : ℝ) = (m : ℝ) := by rw [mul_div_assoc]; exact hjp
          exact (div_eq_iff (ne_of_gt hqR)).mp h1
        exact_mod_cast hmul_q
      have hqdvd : q ∣ (j * p.natAbs) := by
        have h1 : (q : ℤ) ∣ (j : ℤ) * p := ⟨m, by linarith⟩
        simpa [Int.natAbs_mul] using Int.natCast_dvd.mp h1
      exact absurd (Nat.le_of_dvd hj0 (hcop.symm.dvd_of_dvd_mul_right hqdvd)) (not_le_of_gt hjq)
  have hdisj : ∀ (r : ℕ) (i₁ i₂ : Fin M), i₁ ≠ i₂ →
      ¬ SameCircleOrbit P_new (hInv (uPt (2 * i₁.1 + r))) (hInv (uPt (2 * i₂.1 + r))) := by
    intro r i₁ i₂ hne ⟨j, m, hm⟩
    have hm' := congrArg h hm
    rw [hPnew_iter_conj j, hh_right, hgnew_iter _ j, h_add_int, hh_right] at hm'
    have hrat : ((i₁.1 : ℝ) - (i₂.1 : ℝ)) / (M : ℝ) = ((m * (q : ℤ) - (j : ℤ) * p : ℤ) : ℝ) := by
      have h1 := congrArg (fun x => x * (q : ℝ)) hm'
      dsimp only [uPt] at h1
      push_cast at h1 ⊢
      field_simp [ne_of_gt hqR, ne_of_gt hMR] at h1 ⊢
      linarith
    set d : ℤ := m * (q : ℤ) - (j : ℤ) * p
    have hd_eq : (i₁.1 : ℤ) - (i₂.1 : ℤ) = d * (M : ℤ) := by
      have : (i₁.1 : ℝ) - (i₂.1 : ℝ) = (d : ℝ) * (M : ℝ) := (div_eq_iff (ne_of_gt hMR)).mp hrat
      exact_mod_cast this
    have hM_dvd : M ∣ ((i₁.1 : ℤ) - (i₂.1 : ℤ)).natAbs := Int.natCast_dvd.mp ⟨d, by linarith⟩
    have hzero : ((i₁.1 : ℤ) - (i₂.1 : ℤ)).natAbs = 0 := by
      by_contra hnz
      have hge := Nat.le_of_dvd (Nat.pos_of_ne_zero hnz) hM_dvd
      omega
    exact hne (Fin.ext (by omega))
  refine ⟨⟨V_new, hVnew_U⟩, ⟨q, lam₀, hQq, hlam₀_Ioo, P_new, (torusReturnLift_spec hVnew_U.1 hlam₀_Icc).1,
    ⟨fun i => hInv (uPt (2 * i.1 + 1)), fun i => hleast _, fun i => ?_, fun i j hij => hdisj 1 i j hij⟩,
    ⟨fun i => hInv (uPt (2 * i.1)), fun i => hleast _, fun i => ?_, fun i j hij => hdisj 0 i j hij⟩⟩,
    lt_of_lt_of_le hdist_Vnew (min_le_left _ _)⟩
  · rw [hPnew_deriv (2 * i.1 + 1)]
    have hpow : (-1 : ℝ) ^ (2 * i.1 + 1) = -1 := by simp [pow_add, pow_mul]
    rw [hpow]
    exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos hb_pos hfreq_pos, hqR])⟩
  · rw [hPnew_deriv (2 * i.1)]
    have hpow : (-1 : ℝ) ^ (2 * i.1) = 1 := by simp [pow_mul]
    rw [hpow]
    exact Real.one_lt_exp_iff.mpr (by nlinarith [mul_pos hb_pos hfreq_pos, hqR])

/-! ## 4. Main Baire category theorem and corollary for Section 4 -/

/-- **Section 4 (Main Theorem):** Residual arbitrarily fast growth for smooth one-parameter
torus vector field families. -/
theorem theorem_sec4_torus_generic_growth_proof
    (hYoc : YoccozSmoothConjugacy)
    (M_seq : ℕ → ℕ) (hM : ∀ q, 0 < M_seq q) :
    UTorus.Nonempty ∧ IsOpen UTorus ∧
    ∃ R : Set UTorus,
      R ∈ residual UTorus ∧
      ∀ V ∈ R, ∀ (a b : ℝ), 0 ≤ a → a < b → b ≤ 1 →
        (∃ lam₁ ∈ Ioo a b, ∃ lam₂ ∈ Ioo a b,
          liftedRotNum V.1 lam₁ ≠ liftedRotNum V.1 lam₂) →
        ∀ Q : ℕ, ∃ (q : ℕ) (lam : ℝ),
          Q < q ∧ lam ∈ Ioo a b ∧
          HasHyperbolicOrbitsOfPeriod V.1 lam q (M_seq q) := by
  refine ⟨uTorus_nonempty, isOpen_UTorus, ?_⟩
  -- Countable index of rational subintervals `(a, b) ⊆ [0, 1]` and thresholds `Q : ℕ`:
  let Idx := {p : ℚ × ℚ × ℕ // (0 : ℚ) ≤ p.1 ∧ p.1 < p.2.1 ∧ p.2.1 ≤ 1}
  let O_set : Idx → Set UTorus := fun ⟨⟨a, b, Q⟩, _⟩ =>
    (closure (VVar (a : ℝ) (b : ℝ)))ᶜ ∪ UHyp M_seq (a : ℝ) (b : ℝ) Q
  have hO_open : ∀ idx : Idx, IsOpen (O_set idx) := fun ⟨⟨a, b, Q⟩, ha, _, hb⟩ =>
    isClosed_closure.isOpen_compl.union (isOpen_UHyp M_seq (by exact_mod_cast ha) (by exact_mod_cast hb) Q)
  have hO_dense : ∀ idx : Idx, Dense (O_set idx) := by
    rintro ⟨⟨a, b, Q⟩, ha, hab, hb⟩
    rw [Metric.dense_iff]
    intro V ε hε
    by_cases hcl : V ∈ closure (VVar (a : ℝ) (b : ℝ))
    · obtain ⟨V', hV'_mem, hV'_dist⟩ := Metric.mem_closure_iff.mp hcl (ε / 2) (half_pos hε)
      obtain ⟨W, hW_mem, hW_dist⟩ := dense_UHyp_in_VVar hYoc M_seq hM
        (by exact_mod_cast ha) (by exact_mod_cast hab) (by exact_mod_cast hb) Q V' hV'_mem (ε / 2) (half_pos hε)
      refine ⟨W, ?_, Or.inr hW_mem⟩
      rw [Metric.mem_ball]
      calc dist W V ≤ dist W V' + dist V' V := dist_triangle W V' V
        _ < ε / 2 + ε / 2 := add_lt_add hW_dist (by rwa [dist_comm])
        _ = ε := add_halves ε
    · exact ⟨V, Metric.mem_ball_self hε, Or.inl hcl⟩
  let R : Set UTorus := ⋂ idx : Idx, O_set idx
  have hR_res : R ∈ residual UTorus := by
    rw [mem_residual]
    exact ⟨R, Subset.rfl, IsGδ.iInter_of_isOpen hO_open, dense_iInter_of_isOpen hO_open hO_dense⟩
  refine ⟨R, hR_res, fun V hV a b ha hab hb ⟨l₁, hl₁, l₂, hl₂, hne⟩ Q => ?_⟩
  -- Pick rationals `a_q, b_q` with `a ≤ a_q < min l₁ l₂ ≤ max l₁ l₂ < b_q ≤ b`!
  obtain ⟨aq, haq1, haq2⟩ := exists_rat_btwn (lt_min hl₁.1 hl₂.1)
  obtain ⟨bq, hbq1, hbq2⟩ := exists_rat_btwn (max_lt hl₁.2 hl₂.2)
  have haq_ge0 : (0 : ℚ) ≤ aq := by
    have : (0 : ℝ) ≤ (aq : ℝ) := le_trans ha (le_of_lt haq1)
    exact_mod_cast this
  have hbq_le1 : bq ≤ (1 : ℚ) := by
    have : (bq : ℝ) ≤ (1 : ℝ) := le_trans (le_of_lt hbq2) hb
    exact_mod_cast this
  have habq : aq < bq := by
    have : (aq : ℝ) < (bq : ℝ) := lt_trans haq2 (lt_of_le_of_lt (min_le_max) hbq1)
    exact_mod_cast this
  let idx : Idx := ⟨(aq, bq, Q), haq_ge0, habq, hbq_le1⟩
  have hV_O : V ∈ O_set idx := Set.mem_iInter.mp hV idx
  have hV_VVar : V ∈ VVar (aq : ℝ) (bq : ℝ) :=
    ⟨l₁, ⟨lt_of_lt_of_le haq2 (min_le_left _ _), lt_of_le_of_lt (le_max_left _ _) hbq1⟩,
     l₂, ⟨lt_of_lt_of_le haq2 (min_le_right _ _), lt_of_le_of_lt (le_max_right _ _) hbq1⟩, hne⟩
  rcases hV_O with hnot_cl | hhyp
  · exact absurd (subset_closure hV_VVar) hnot_cl
  · obtain ⟨q, lam, hQq, hlam, horb⟩ := hhyp
    exact ⟨q, lam, hQq, ⟨lt_trans haq1 hlam.1, lt_trans hlam.2 hbq2⟩, horb⟩

/-- **Section 4 (Corollary):** No residual subset of `UTorus` admits a uniform bound on
hyperbolic periodic orbits per member. -/
theorem corollary_sec4_no_residual_uniform_bound_proof
    (hYoc : YoccozSmoothConjugacy) :
    ¬ ∃ R : Set UTorus, R ∈ residual UTorus ∧
        ∀ V ∈ R, ∃ B : ℕ, ∀ lam ∈ Icc (0 : ℝ) 1, ∀ q M : ℕ,
          HasHyperbolicOrbitsOfPeriod V.1 lam q M → M ≤ B := by
  rintro ⟨R₁, hR₁_res, hR₁_bdd⟩
  obtain ⟨hUne, _, R₂, hR₂_res, hR₂_grow⟩ :=
    theorem_sec4_torus_generic_growth_proof hYoc (fun q => q + 1) (fun q => Nat.succ_pos q)
  have hne_U : Nonempty UTorus := hUne.to_subtype
  have hinter_res : R₁ ∩ R₂ ∈ residual UTorus := Filter.inter_mem hR₁_res hR₂_res
  have hinter_ne : (R₁ ∩ R₂).Nonempty :=
    (dense_of_mem_residual hinter_res).nonempty
  obtain ⟨V, hV₁, hV₂⟩ := hinter_ne
  obtain ⟨B, hB⟩ := hR₁_bdd V hV₁
  -- Since `V ∈ UTorus`, `liftedRotNum V.1` varies on `[0, 1]`, hence by continuity on `(0, 1)`!
  obtain ⟨l₁, hl₁, l₂, hl₂, hne⟩ := V.2.2
  have hvar_Ioo : ∃ u₁ ∈ Ioo (0 : ℝ) 1, ∃ u₂ ∈ Ioo (0 : ℝ) 1,
      liftedRotNum V.1 u₁ ≠ liftedRotNum V.1 u₂ := by
    set ε := |liftedRotNum V.1 l₁ - liftedRotNum V.1 l₂| / 3
    have hε : 0 < ε := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
    obtain ⟨δ₁, hδ₁, hrot₁⟩ := liftedRotNum_continuous V.2.1 hl₁ hε
    obtain ⟨δ₂, hδ₂, hrot₂⟩ := liftedRotNum_continuous V.2.1 hl₂ hε
    have hex_near : ∀ (l : ℝ) (hl : l ∈ Icc (0 : ℝ) 1) (δ : ℝ), 0 < δ →
        ∃ u ∈ Ioo (0 : ℝ) 1, |u - l| < δ := by
      intro l hl δ hδ
      by_cases hl0 : l < 1 / 2
      · set u := l + min (δ / 2) (1 / 4)
        exact ⟨u, ⟨by linarith [hl.1, lt_min (half_pos hδ) (by norm_num : (0 : ℝ) < 1 / 4)],
          by linarith [min_le_right (δ / 2) (1 / 4)]⟩,
          by rw [show u - l = min (δ / 2) (1 / 4) by ring, abs_of_pos (lt_min (half_pos hδ) (by norm_num))]
             exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)⟩
      · set u := l - min (δ / 2) (1 / 4)
        exact ⟨u, ⟨by linarith [min_le_right (δ / 2) (1 / 4)],
          by linarith [hl.2, lt_min (half_pos hδ) (by norm_num : (0 : ℝ) < 1 / 4)]⟩,
          by rw [show u - l = -min (δ / 2) (1 / 4) by ring, abs_neg, abs_of_pos (lt_min (half_pos hδ) (by norm_num))]
             exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)⟩
    obtain ⟨u₁, hu₁, hu₁_c⟩ := hex_near l₁ hl₁ δ₁ hδ₁
    obtain ⟨u₂, hu₂, hu₂_c⟩ := hex_near l₂ hl₂ δ₂ hδ₂
    have h1 := (hrot₁ V.1 u₁ (by simp [hδ₁]) ⟨le_of_lt hu₁.1, le_of_lt hu₁.2⟩ hu₁_c).2
    have h2 := (hrot₂ V.1 u₂ (by simp [hδ₂]) ⟨le_of_lt hu₂.1, le_of_lt hu₂.2⟩ hu₂_c).2
    refine ⟨u₁, hu₁, u₂, hu₂, fun heq => ?_⟩
    have hrew : liftedRotNum V.1 l₁ - liftedRotNum V.1 l₂ =
        -(liftedRotNum V.1 u₁ - liftedRotNum V.1 l₁) + (liftedRotNum V.1 u₂ - liftedRotNum V.1 l₂) := by linarith
    have htri : |liftedRotNum V.1 l₁ - liftedRotNum V.1 l₂| ≤
        |liftedRotNum V.1 u₁ - liftedRotNum V.1 l₁| + |liftedRotNum V.1 u₂ - liftedRotNum V.1 l₂| := by
      rw [hrew]; calc _ ≤ _ := abs_add_le _ _
        _ = _ := by rw [abs_neg]
    linarith [h1, h2, show |liftedRotNum V.1 l₁ - liftedRotNum V.1 l₂| = 3 * ε by dsimp only [ε]; ring]
  obtain ⟨q, lam, hBq, hlam, horb⟩ := hR₂_grow V hV₂ 0 1 le_rfl zero_lt_one le_rfl hvar_Ioo B
  have hle : q + 1 ≤ B := hB lam ⟨le_of_lt hlam.1, le_of_lt hlam.2⟩ q (q + 1) horb
  omega

end SurfaceCycles