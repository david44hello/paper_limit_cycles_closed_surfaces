-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SurfaceCycles.Defs
public import SurfaceCycles.Proofs.Sec2RP2AndDiffeo
public import SurfaceCycles.Proofs.Sec2KleinCount
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Section 2.2: Higher-genus branched covers `Σ_g`, blow-ups `N_h`, and the full dichotomy

This module proves:
1. `time_rescale_bijection`: global time-reparametrization of a Lipschitz nonnegative
   rescaling factor `f : ℝ → ℝ` with `f 0 > 0` (the integral `∫ (f t)⁻¹ dt` diverges at
   every zero of `f`, so the reparametrized trajectory stays in `{f > 0}` for all `u ∈ ℝ`).
2. `branchedCover_unbounded_hyperbolic`: on any standard genus-`g` branched double cover
   `Σ_g → T²` (`g ≥ 2`), lifting a two-parameter torus family via
   `(|w|² X, ½ w̄ Dh_g X)` yields a jointly real analytic family with unbounded numbers of
   hyperbolic periodic orbits.
3. `blowup_unbounded_hyperbolic`: on any standard `(h - 2)`-point real projective blow-up
   `N_h → T²` (`h ≥ 3`), multiplying by `blowupFactor h` yields a jointly real analytic
   family (proved analytic across the exceptional divisors via `dslope Complex.sin 0`)
   with unbounded numbers of hyperbolic periodic orbits.
4. `theorem_sec2_uniform_finiteness_dichotomy_proof`: the complete Section 2 dichotomy
   across all closed connected real analytic surfaces.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff Classical

namespace SurfaceCycles

/-! ## 1. Global time-reparametrization for Lipschitz nonnegative rescaling factors -/

/-- If `f : ℝ → ℝ` is continuous, nonnegative, bounded above, globally `L`-Lipschitz, and
strictly positive at `0`, then the ODE `t'(u) = f(t(u)), t(0) = 0` has a global strictly
increasing `C¹` solution `t_of_u : ℝ → ℝ` staying inside `{t | 0 < f t}` for all `u ∈ ℝ`,
and for any `T > 0` with `f > 0` on `[0, T]`, `t_of_u U = T` at `U = ∫_0^T (f t)⁻¹ dt`. -/
theorem time_rescale_bijection {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_nn : ∀ t, 0 ≤ f t) (hf_0 : 0 < f 0)
    {M : ℝ} (hM : 0 < M) (hf_bdd : ∀ t, f t ≤ M)
    {L : ℝ} (hL : 0 < L) (hf_lip : ∀ t₁ t₂, |f t₁ - f t₂| ≤ L * |t₁ - t₂|) :
    ∃ t_of_u : ℝ → ℝ,
      t_of_u 0 = 0 ∧ StrictMono t_of_u ∧ Continuous t_of_u ∧
      (∀ u, 0 < f (t_of_u u)) ∧
      (∀ u, HasDerivAt t_of_u (f (t_of_u u)) u) ∧
      (∀ T : ℝ, (∀ s ∈ uIcc 0 T, 0 < f s) →
        t_of_u (∫ s in (0 : ℝ)..T, (f s)⁻¹) = T) := by
  -- Define the open interval `S := {t | ∀ s ∈ uIcc 0 t, 0 < f s}` containing `0`:
  let S : Set ℝ := {t : ℝ | ∀ s ∈ uIcc (0 : ℝ) t, 0 < f s}
  have hS_0 : (0 : ℝ) ∈ S := by intro s hs; rw [uIcc_self, mem_singleton_iff] at hs; rwa [hs]
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro t ht
    have hcomp : IsCompact (uIcc (0 : ℝ) t) := isCompact_uIcc
    have hpos_t : 0 < f t := ht t right_mem_uIcc
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hf_cont) t hpos_t
    refine ⟨δ, hδ_pos, fun t' ht' s hs => ?_⟩
    by_cases hst : s ∈ uIcc (0 : ℝ) t
    · exact ht s hst
    · -- `s` lies between `t` and `t'`, so `dist s t < δ`:
      apply hδ
      rw [Metric.mem_ball, Real.dist_eq] at ht' ⊢
      rw [mem_uIcc] at hs hst
      rcases hs with ⟨hs0, hst'⟩ | ⟨hst', hs0⟩
      · have hgt : t < s := by
          by_contra hle; push_neg at hle
          exact hst (Or.inl ⟨hs0, hle⟩)
        rw [abs_of_pos (sub_pos.mpr hgt)]
        have ht'_gt : t < t' := lt_of_lt_of_le hgt hst'
        rw [abs_of_pos (sub_pos.mpr ht'_gt)] at ht'
        linarith
      · have hlt : s < t := by
          by_contra hge; push_neg at hge
          exact hst (Or.inr ⟨hge, hs0⟩)
        rw [abs_of_neg (sub_neg.mpr hlt)]
        have ht'_lt : t' < t := lt_of_le_of_lt hst' hlt
        rw [abs_of_neg (sub_neg.mpr ht'_lt)] at ht'
        linarith
  -- `S` is order-connected (an interval containing `0`):
  have hS_ord : OrdConnected S := by
    constructor
    intro a ha b hb x hx s hs
    by_cases hax : s ∈ uIcc (0 : ℝ) a
    · exact ha s hax
    · by_cases hbx : s ∈ uIcc (0 : ℝ) b
      · exact hb s hbx
      · exfalso
        rw [mem_uIcc] at hs hax hbx
        rcases hs with ⟨hs0, hsx⟩ | ⟨hsx, hs0⟩
        · exact hbx (Or.inl ⟨hs0, le_trans hsx hx.2⟩)
        · exact hax (Or.inr ⟨le_trans hx.1 hsx, hs0⟩)
  -- Time map `u(t) := ∫_0^t (f s)⁻¹ ds` on `S`:
  let u : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, (f s)⁻¹
  have hu_deriv : ∀ t ∈ S, HasDerivAt u (f t)⁻¹ t := by
    intro t ht
    have hcont_on : ContinuousOn (fun s => (f s)⁻¹) S :=
      hf_cont.continuousOn.inv₀ (fun s hs => ne_of_gt (hs s right_mem_uIcc))
    have hsub : uIcc (0 : ℝ) t ⊆ S := fun s hs r hr => by
      have h1 : uIcc (0 : ℝ) s ⊆ uIcc (0 : ℝ) t := uIcc_subset_uIcc left_mem_uIcc hs
      exact ht r (h1 hr)
    have hint : IntervalIntegrable (fun s => (f s)⁻¹) MeasureTheory.volume 0 t :=
      (hcont_on.mono hsub).intervalIntegrable
    have hnhds : S ∈ 𝓝 t := hS_open.mem_nhds ht
    have hcont_at : ContinuousAt (fun s => (f s)⁻¹) t := hcont_on.continuousAt hnhds
    have hsm : StronglyMeasurableAtFilter (fun s => (f s)⁻¹) (𝓝 t) MeasureTheory.volume :=
      (hf_cont.measurable.inv.stronglyMeasurable).stronglyMeasurableAtFilter
    exact intervalIntegral.integral_hasDerivAt_right hint hsm hcont_at
  have hu_mono : StrictMonoOn u S := by
    intro a ha b hb hab
    have hsub : Icc a b ⊆ S := hS_ord.out ha hb
    have hcont_on : ContinuousOn (fun s => (f s)⁻¹) (Icc a b) :=
      hf_cont.continuousOn.inv₀ (fun s hs => ne_of_gt (hsub hs s right_mem_uIcc))
    have hu_ab : u b - u a = ∫ s in a..b, (f s)⁻¹ := by
      have hint1 : IntervalIntegrable (fun s => (f s)⁻¹) MeasureTheory.volume 0 a :=
        (hf_cont.continuousOn.inv₀ (fun s hs => ne_of_gt (ha s hs))).intervalIntegrable
      have hint2 : IntervalIntegrable (fun s => (f s)⁻¹) MeasureTheory.volume a b :=
        hcont_on.intervalIntegrable_of_Icc (le_of_lt hab)
      have hadd := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
      dsimp only [u]; linarith
    have hpos_int : 0 < ∫ s in a..b, (f s)⁻¹ := by
      have hle : ∫ _ in a..b, (M : ℝ)⁻¹ ≤ ∫ s in a..b, (f s)⁻¹ := by
        refine intervalIntegral.integral_mono_on (le_of_lt hab) intervalIntegrable_const
          (hcont_on.intervalIntegrable_of_Icc (le_of_lt hab)) fun s hs => ?_
        exact inv_anti₀ (hsub hs s right_mem_uIcc) (hf_bdd s)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      have hpos_rhs : 0 < (b - a) * M⁻¹ := mul_pos (sub_pos.mpr hab) (inv_pos.mpr hM)
      linarith
    linarith
  -- Show `u '' S = Set.univ` (unbounded above and below):
  have hu_above : ∀ Y : ℝ, ∃ t ∈ S, Y < u t := by
    intro Y
    by_cases hzero : ∃ t > 0, f t = 0
    · set Z : Set ℝ := {t : ℝ | 0 < t ∧ f t = 0}
      have hZ_ne : Z.Nonempty := hzero
      have hZ_bdd : BddBelow Z := ⟨0, fun t ht => le_of_lt ht.1⟩
      set tPlus : ℝ := sInf Z
      have htPlus_pos : 0 < tPlus := by
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hf_cont) 0 hf_0
        have hle : δ ≤ tPlus := le_csInf hZ_ne fun t ht => by
          by_contra hlt; push_neg at hlt
          have hpos : 0 < f t := hδ (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact hlt)
          linarith [ht.2]
        linarith
      have hftPlus : f tPlus = 0 := by
        have hcl : IsClosed {t : ℝ | 0 ≤ t ∧ f t = 0} :=
          isClosed_Ici.inter (isClosed_eq hf_cont continuous_const)
        have hmem : tPlus ∈ closure Z := csInf_mem_closure hZ_ne hZ_bdd
        have hsub : Z ⊆ {t : ℝ | 0 ≤ t ∧ f t = 0} := fun t ht => ⟨le_of_lt ht.1, ht.2⟩
        exact (hcl.closure_subset_iff.mpr hsub hmem).2
      have hIco_S : Ico (0 : ℝ) tPlus ⊆ S := by
        intro t ht s hs
        rw [uIcc_of_le ht.1] at hs
        have hne : f s ≠ 0 := by
          intro h0
          rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
          · linarith
          · have : tPlus ≤ s := csInf_le hZ_bdd ⟨hs_pos, h0⟩
            linarith [hs.2, ht.2]
        exact lt_of_le_of_ne (hf_nn s) hne.symm
      -- For `t ∈ (0, tPlus)`, `u t ≥ L⁻¹ * log (tPlus / (tPlus - t))`:
      set t : ℝ := tPlus * (1 - Real.exp (-(L * (|Y| + 1))))
      have hexp_pos : 0 < Real.exp (-(L * (|Y| + 1))) := Real.exp_pos _
      have hexp_lt1 : Real.exp (-(L * (|Y| + 1))) < 1 := by
        rw [Real.exp_lt_one_iff]; nlinarith [abs_nonneg Y]
      have ht_mem : t ∈ Ico (0 : ℝ) tPlus := by
        dsimp only [t]; constructor <;> nlinarith
      have ht_S : t ∈ S := hIco_S ht_mem
      refine ⟨t, ht_S, ?_⟩
      have hcont_f : ContinuousOn (fun s => (f s)⁻¹) (Icc 0 t) :=
        hf_cont.continuousOn.inv₀ (fun s hs => ne_of_gt (hIco_S ⟨hs.1, lt_of_le_of_lt hs.2 ht_mem.2⟩ s right_mem_uIcc))
      have hcont_g : ContinuousOn (fun s => L⁻¹ * (tPlus - s)⁻¹) (Icc 0 t) :=
        continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).inv₀
          (fun s hs => sub_ne_zero.mpr (ne_of_gt (lt_of_le_of_lt hs.2 ht_mem.2))))
      have hmono_int : (∫ s in (0 : ℝ)..t, L⁻¹ * (tPlus - s)⁻¹) ≤ u t := by
        refine intervalIntegral.integral_mono_on ht_mem.1
          (hcont_g.intervalIntegrable_of_Icc ht_mem.1) (hcont_f.intervalIntegrable_of_Icc ht_mem.1)
          fun s hs => ?_
        have hpos_fs : 0 < f s := hIco_S ⟨hs.1, lt_of_le_of_lt hs.2 ht_mem.2⟩ s right_mem_uIcc
        have hpos_ts : 0 < tPlus - s := sub_pos.mpr (lt_of_le_of_lt hs.2 ht_mem.2)
        have hlip_s : f s ≤ L * (tPlus - s) := by
          have h1 := hf_lip s tPlus
          rw [hftPlus, sub_zero, abs_of_pos hpos_fs, abs_of_neg (sub_neg.mpr (lt_of_le_of_lt hs.2 ht_mem.2))] at h1
          linarith
        have hinv := inv_anti₀ hpos_fs hlip_s
        rw [mul_inv] at hinv
        exact hinv
      -- Evaluate `∫_0^t L⁻¹ * (tPlus - s)⁻¹ ds = L⁻¹ * log (tPlus / (tPlus - t))`:
      have hftc : (∫ s in (0 : ℝ)..t, L⁻¹ * (tPlus - s)⁻¹) =
          L⁻¹ * (-Real.log (tPlus - t) - (-Real.log (tPlus - 0))) := by
        rw [intervalIntegral.integral_const_mul]
        congr 1
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s => -Real.log (tPlus - s))
          (fun s hs => ?_)
          (((continuousOn_const (s := Icc 0 t)).sub continuousOn_id |>.inv₀
            (fun s hs => sub_ne_zero.mpr (ne_of_gt (lt_of_le_of_lt hs.2 ht_mem.2)))).intervalIntegrable_of_Icc ht_mem.1)
        rw [uIcc_of_le ht_mem.1] at hs
        have hne : tPlus - s ≠ 0 := ne_of_gt (sub_pos.mpr (lt_of_le_of_lt hs.2 ht_mem.2))
        have hd1 : HasDerivAt (fun x => tPlus - x) (-1) s := (hasDerivAt_id s).const_sub tPlus
        have hd2 : HasDerivAt (fun x => -Real.log (tPlus - x)) ((tPlus - s)⁻¹) s := by
          have h0 : HasDerivAt (fun x => -Real.log (tPlus - x)) (-((tPlus - s)⁻¹ * (-1))) s :=
            ((Real.hasDerivAt_log hne).comp s hd1).neg
          convert h0 using 1; ring
        exact hd2
      have hsub_t : tPlus - t = tPlus * Real.exp (-(L * (|Y| + 1))) := by dsimp only [t]; ring
      rw [hsub_t, sub_zero, Real.log_mul (ne_of_gt htPlus_pos) (ne_of_gt hexp_pos), Real.log_exp] at hftc
      have hval : L⁻¹ * (-(Real.log tPlus + -(L * (|Y| + 1))) - -Real.log tPlus) = |Y| + 1 := by
        field_simp [ne_of_gt hL]; ring
      rw [hval] at hftc
      linarith [le_abs_self Y]
    · -- No positive zeros: `[0, +∞) ⊆ S`, and `u t ≥ t / M`!
      push_neg at hzero
      have hpos_all : ∀ t ≥ 0, 0 < f t := fun t ht => by
        rcases eq_or_lt_of_le ht with rfl | ht_pos
        · exact hf_0
        · exact lt_of_le_of_ne (hf_nn t) (hzero t ht_pos).symm
      set t : ℝ := M * (|Y| + 1)
      have ht_pos : 0 < t := by positivity
      have ht_S : t ∈ S := fun s hs => by rw [uIcc_of_le (le_of_lt ht_pos)] at hs; exact hpos_all s hs.1
      refine ⟨t, ht_S, ?_⟩
      have hcont_f : ContinuousOn (fun s => (f s)⁻¹) (Icc 0 t) :=
        hf_cont.continuousOn.inv₀ (fun s hs => ne_of_gt (hpos_all s hs.1))
      have hle : (∫ _ in (0 : ℝ)..t, (M : ℝ)⁻¹) ≤ u t := by
        refine intervalIntegral.integral_mono_on (le_of_lt ht_pos) intervalIntegrable_const
          (hcont_f.intervalIntegrable_of_Icc (le_of_lt ht_pos)) fun s hs =>
          inv_anti₀ (hpos_all s hs.1) (hf_bdd s)
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
      have htM : t * M⁻¹ = |Y| + 1 := by dsimp only [t]; field_simp [ne_of_gt hM]
      rw [htM] at hle
      linarith [le_abs_self Y]
  have hu_below : ∀ Y : ℝ, ∃ t ∈ S, u t < Y := by
    intro Y
    by_cases hzero : ∃ t < 0, f t = 0
    · set Z : Set ℝ := {t : ℝ | t < 0 ∧ f t = 0}
      have hZ_ne : Z.Nonempty := hzero
      have hZ_bdd : BddAbove Z := ⟨0, fun t ht => le_of_lt ht.1⟩
      set tMinus : ℝ := sSup Z
      have htMinus_neg : tMinus < 0 := by
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hf_cont) 0 hf_0
        have hle : tMinus ≤ -δ := csSup_le hZ_ne fun t ht => by
          by_contra hgt; push_neg at hgt
          have hpos : 0 < f t := hδ (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg ht.1]; linarith)
          linarith [ht.2]
        linarith
      have hftMinus : f tMinus = 0 := by
        have hcl : IsClosed {t : ℝ | t ≤ 0 ∧ f t = 0} :=
          isClosed_Iic.inter (isClosed_eq hf_cont continuous_const)
        have hmem : tMinus ∈ closure Z := csSup_mem_closure hZ_ne hZ_bdd
        have hsub : Z ⊆ {t : ℝ | t ≤ 0 ∧ f t = 0} := fun t ht => ⟨le_of_lt ht.1, ht.2⟩
        exact (hcl.closure_subset_iff.mpr hsub hmem).2
      have hIoc_S : Ioc tMinus 0 ⊆ S := by
        intro t ht s hs
        rw [uIcc_of_ge ht.2] at hs
        have hne : f s ≠ 0 := by
          intro h0
          rcases eq_or_lt_of_le hs.2 with rfl | hs_neg
          · linarith
          · have : s ≤ tMinus := le_csSup hZ_bdd ⟨hs_neg, h0⟩
            linarith [hs.1, ht.1]
        exact lt_of_le_of_ne (hf_nn s) hne.symm
      set t : ℝ := tMinus * (1 - Real.exp (-(L * (|Y| + 1))))
      have hexp_pos : 0 < Real.exp (-(L * (|Y| + 1))) := Real.exp_pos _
      have hexp_lt1 : Real.exp (-(L * (|Y| + 1))) < 1 := by
        rw [Real.exp_lt_one_iff]; nlinarith [abs_nonneg Y]
      have ht_mem : t ∈ Ioc tMinus 0 := by
        dsimp only [t]; constructor <;> nlinarith
      have ht_S : t ∈ S := hIoc_S ht_mem
      refine ⟨t, ht_S, ?_⟩
      have hcont_f : ContinuousOn (fun s => (f s)⁻¹) (Icc t 0) :=
        hf_cont.continuousOn.inv₀ (fun s hs => ne_of_gt (hIoc_S ⟨lt_of_lt_of_le ht_mem.1 hs.1, hs.2⟩ s right_mem_uIcc))
      have hcont_g : ContinuousOn (fun s => L⁻¹ * (s - tMinus)⁻¹) (Icc t 0) :=
        continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀
          (fun s hs => sub_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le ht_mem.1 hs.1))))
      have hmono_int : (∫ s in t..(0 : ℝ), L⁻¹ * (s - tMinus)⁻¹) ≤ ∫ s in t..(0 : ℝ), (f s)⁻¹ := by
        refine intervalIntegral.integral_mono_on ht_mem.2
          (hcont_g.intervalIntegrable_of_Icc ht_mem.2) (hcont_f.intervalIntegrable_of_Icc ht_mem.2)
          fun s hs => ?_
        have hpos_fs : 0 < f s := hIoc_S ⟨lt_of_lt_of_le ht_mem.1 hs.1, hs.2⟩ s right_mem_uIcc
        have hlip_s : f s ≤ L * (s - tMinus) := by
          have h1 := hf_lip s tMinus
          rw [hftMinus, sub_zero, abs_of_pos hpos_fs, abs_of_pos (sub_pos.mpr (lt_of_lt_of_le ht_mem.1 hs.1))] at h1
          exact h1
        have hinv := inv_anti₀ hpos_fs hlip_s
        rw [mul_inv] at hinv
        exact hinv
      have hftc : (∫ s in t..(0 : ℝ), L⁻¹ * (s - tMinus)⁻¹) =
          L⁻¹ * (Real.log (0 - tMinus) - Real.log (t - tMinus)) := by
        rw [intervalIntegral.integral_const_mul]
        congr 1
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s => Real.log (s - tMinus))
          (fun s hs => ?_)
          (((continuousOn_id (s := Icc t 0)).sub continuousOn_const |>.inv₀
            (fun s hs => sub_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le ht_mem.1 hs.1)))).intervalIntegrable_of_Icc ht_mem.2)
        rw [uIcc_of_le ht_mem.2] at hs
        have hne : s - tMinus ≠ 0 := ne_of_gt (sub_pos.mpr (lt_of_lt_of_le ht_mem.1 hs.1))
        have hd1 : HasDerivAt (fun x => x - tMinus) 1 s := (hasDerivAt_id s).sub_const tMinus
        have hd2 : HasDerivAt (fun x => Real.log (x - tMinus)) ((s - tMinus)⁻¹) s := by
          simpa [Function.comp_def, mul_one] using (Real.hasDerivAt_log hne).comp s hd1
        exact hd2
      have hsub_t : t - tMinus = (-tMinus) * Real.exp (-(L * (|Y| + 1))) := by dsimp only [t]; ring
      rw [zero_sub, hsub_t, Real.log_mul (ne_of_gt (neg_pos.mpr htMinus_neg)) (ne_of_gt hexp_pos), Real.log_exp] at hftc
      have hval : L⁻¹ * (Real.log (-tMinus) - (Real.log (-tMinus) + -(L * (|Y| + 1)))) = |Y| + 1 := by
        field_simp [ne_of_gt hL]; ring
      rw [hval] at hftc
      have husym : u t = -(∫ s in t..(0 : ℝ), (f s)⁻¹) := by
        dsimp only [u]; rw [intervalIntegral.integral_symm]
      linarith [neg_abs_le Y]
    · push_neg at hzero
      have hpos_all : ∀ t ≤ 0, 0 < f t := fun t ht => by
        rcases eq_or_lt_of_le ht with rfl | ht_neg
        · exact hf_0
        · exact lt_of_le_of_ne (hf_nn t) (hzero t ht_neg).symm
      set t : ℝ := -(M * (|Y| + 1))
      have ht_neg : t < 0 := by dsimp only [t]; nlinarith [abs_nonneg Y]
      have ht_S : t ∈ S := fun s hs => by rw [uIcc_of_ge (le_of_lt ht_neg)] at hs; exact hpos_all s hs.2
      refine ⟨t, ht_S, ?_⟩
      have hcont_f : ContinuousOn (fun s => (f s)⁻¹) (Icc t 0) :=
        hf_cont.continuousOn.inv₀ (fun s hs => ne_of_gt (hpos_all s hs.2))
      have hle : (∫ _ in t..(0 : ℝ), (M : ℝ)⁻¹) ≤ ∫ s in t..(0 : ℝ), (f s)⁻¹ := by
        refine intervalIntegral.integral_mono_on (le_of_lt ht_neg) intervalIntegrable_const
          (hcont_f.intervalIntegrable_of_Icc (le_of_lt ht_neg)) fun s hs =>
          inv_anti₀ (hpos_all s hs.2) (hf_bdd s)
      rw [intervalIntegral.integral_const, smul_eq_mul, zero_sub] at hle
      have htM : (-t) * M⁻¹ = |Y| + 1 := by dsimp only [t]; field_simp [ne_of_gt hM]
      rw [htM] at hle
      have husym : u t = -(∫ s in t..(0 : ℝ), (f s)⁻¹) := by
        dsimp only [u]; rw [intervalIntegral.integral_symm]
      linarith [neg_abs_le Y]
  -- By IVT, for every `y : ℝ` there is a unique `t ∈ S` with `u t = y`:
  have hsurj : ∀ y : ℝ, ∃ t ∈ S, u t = y := by
    intro y
    obtain ⟨t₁, ht₁, hlt1⟩ := hu_below y
    obtain ⟨t₂, ht₂, hgt2⟩ := hu_above y
    have ht1_lt_t2 : t₁ < t₂ := by
      by_contra hge; push_neg at hge
      have := hu_mono.monotoneOn ht₂ ht₁ hge; linarith
    have hcont_u : ContinuousOn u (Icc t₁ t₂) := fun s hs =>
      (hu_deriv s (hS_ord.out ht₁ ht₂ hs)).continuousAt.continuousWithinAt
    obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc (le_of_lt ht1_lt_t2) hcont_u ⟨le_of_lt hlt1, le_of_lt hgt2⟩
    exact ⟨t, hS_ord.out ht₁ ht₂ ht_mem, ht_eq⟩
  let t_of_u : ℝ → ℝ := fun y => Classical.choose (hsurj y)
  have ht_mem_S : ∀ y, t_of_u y ∈ S := fun y => (Classical.choose_spec (hsurj y)).1
  have ht_right : ∀ y, u (t_of_u y) = y := fun y => (Classical.choose_spec (hsurj y)).2
  have ht_left : ∀ t ∈ S, t_of_u (u t) = t := fun t ht =>
    hu_mono.injOn (ht_mem_S (u t)) ht (ht_right (u t))
  have ht_zero : t_of_u 0 = 0 := by
    have hu0 : u 0 = 0 := by dsimp only [u]; simp
    conv_lhs => rw [← hu0]
    exact ht_left 0 hS_0
  have ht_mono : StrictMono t_of_u := by
    intro y₁ y₂ hlt
    by_contra hge; push_neg at hge
    have := hu_mono.monotoneOn (ht_mem_S y₂) (ht_mem_S y₁) hge
    rw [ht_right, ht_right] at this; linarith
  have ht_cont : Continuous t_of_u := by
    rw [continuous_iff_continuousAt]; intro y
    rw [Metric.continuousAt_iff]; intro ε hε
    set t := t_of_u y
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp hS_open t (ht_mem_S y)
    set r := min (ε / 2) (δ / 2)
    have hr_pos : 0 < r := lt_min (half_pos hε) (half_pos hδ_pos)
    have htm_S : t - r ∈ S := hδ (by rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hr_pos]; linarith [min_le_right (ε / 2) (δ / 2)])
    have htp_S : t + r ∈ S := hδ (by rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hr_pos]; linarith [min_le_right (ε / 2) (δ / 2)])
    have hlo : u (t - r) < y := by rw [← ht_right y]; exact hu_mono htm_S (ht_mem_S y) (by linarith)
    have hhi : y < u (t + r) := by rw [← ht_right y]; exact hu_mono (ht_mem_S y) htp_S (by linarith)
    refine ⟨min (y - u (t - r)) (u (t + r) - y), lt_min (by linarith) (by linarith), fun y' hy' => ?_⟩
    rw [Real.dist_eq, abs_lt] at hy' ⊢
    have h1 : u (t - r) < y' := by linarith [min_le_left (y - u (t - r)) (u (t + r) - y)]
    have h2 : y' < u (t + r) := by linarith [min_le_right (y - u (t - r)) (u (t + r) - y)]
    have h3 : t - r < t_of_u y' := by rw [← ht_left (t - r) htm_S]; exact ht_mono h1
    have h4 : t_of_u y' < t + r := by rw [← ht_left (t + r) htp_S]; exact ht_mono h2
    have hr_lt : r < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    exact ⟨by linarith, by linarith⟩
  have ht_pos : ∀ y, 0 < f (t_of_u y) := fun y => ht_mem_S y (t_of_u y) right_mem_uIcc
  have ht_deriv : ∀ y, HasDerivAt t_of_u (f (t_of_u y)) y := by
    intro y
    have hinv_ne : (f (t_of_u y))⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt (ht_pos y))
    have hd := HasDerivAt.of_local_left_inverse ht_cont.continuousAt
      (hu_deriv (t_of_u y) (ht_mem_S y)) hinv_ne (Filter.Eventually.of_forall ht_right)
    simpa [inv_inv] using hd
  exact ⟨t_of_u, ht_zero, ht_mono, ht_cont, ht_pos, ht_deriv, fun T hT => ht_left T hT⟩

/-! ## 2. Real analytic `sinc` and `2 × 2` Cramer inverse helpers -/

/-- Entire real analytic `sinc` function `u ↦ sin u / u` (with `realSinc 0 = 1`),
obtained by restricting `dslope Complex.sin 0` from `ℂ` to `ℝ`. -/
noncomputable def realSinc (u : ℝ) : ℝ :=
  (dslope Complex.sin 0 (u : ℂ)).re

lemma realSinc_analyticOnNhd : AnalyticOnNhd ℝ realSinc Set.univ := by
  have hdiffC : DifferentiableOn ℂ (dslope Complex.sin 0) Set.univ :=
    (Complex.differentiableOn_dslope (s := Set.univ) (c := 0) univ_mem).mpr
      Complex.differentiable_sin.differentiableOn
  have hanC : AnalyticOnNhd ℂ (dslope Complex.sin 0) Set.univ :=
    hdiffC.analyticOnNhd isOpen_univ
  intro u _
  have h1 : AnalyticAt ℝ (fun x : ℝ => Complex.reCLM (dslope Complex.sin 0 (x : ℂ))) u :=
    (Complex.reCLM.analyticAt _).comp
      (((hanC (u : ℂ) (mem_univ _)).restrictScalars).comp (Complex.ofRealCLM.analyticAt u))
  exact h1

lemma mul_realSinc (u : ℝ) : u * realSinc u = Real.sin u := by
  have hC := sub_smul_dslope Complex.sin (0 : ℂ) (u : ℂ)
  rw [sub_zero, Complex.sin_zero, sub_zero, smul_eq_mul] at hC
  have hre := congrArg Complex.re hC
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    ← Complex.ofReal_sin] at hre
  exact hre

lemma one_sub_cos_eq_sq_realSinc (u : ℝ) :
    1 - Real.cos u = (u ^ 2 / 2) * (realSinc (u / 2)) ^ 2 := by
  have h1 : 1 - Real.cos u = 2 * Real.sin (u / 2) ^ 2 := by
    have hcos := Real.cos_two_mul (u / 2)
    have h2 : 2 * (u / 2) = u := by ring
    rw [h2] at hcos
    have hsq := Real.sin_sq_add_cos_sq (u / 2)
    linarith
  rw [h1, ← mul_realSinc (u / 2)]
  ring

/-- Explicit `2 × 2` adjugate of a continuous linear map `L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)`. -/
noncomputable def adj2 (L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) (v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![L ![0, 1] 1 * v 0 - L ![0, 1] 0 * v 1,
    -L ![1, 0] 1 * v 0 + L ![1, 0] 0 * v 1]

/-- Explicit `2 × 2` Cramer determinant matching `L.toLinearMap.det`. -/
noncomputable def detCLM2 (L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) : ℝ :=
  L ![1, 0] 0 * L ![0, 1] 1 - L ![0, 1] 0 * L ![1, 0] 1

lemma detCLM2_eq_det (L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) :
    detCLM2 L = L.toLinearMap.det := by
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 2)), Matrix.det_fin_two]
  unfold detCLM2
  have hb0 : Pi.basisFun ℝ (Fin 2) 0 = ![1, 0] := by ext i; fin_cases i <;> simp
  have hb1 : Pi.basisFun ℝ (Fin 2) 1 = ![0, 1] := by ext i; fin_cases i <;> simp
  simp only [LinearMap.toMatrix_apply, Pi.basisFun_repr, ContinuousLinearMap.coe_coe, hb0, hb1]

lemma clm2_apply_decomp (L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) (v : Fin 2 → ℝ) :
    L v = v 0 • L ![1, 0] + v 1 • L ![0, 1] := by
  have hv : v = v 0 • (![1, 0] : Fin 2 → ℝ) + v 1 • (![0, 1] : Fin 2 → ℝ) := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul]

lemma apply_adj2 (L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) (v : Fin 2 → ℝ) :
    L (adj2 L v) = detCLM2 L • v := by
  rw [clm2_apply_decomp]
  ext i; fin_cases i <;> simp [adj2, detCLM2] <;> ring

lemma adj2_apply (L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) (v : Fin 2 → ℝ) :
    adj2 L (L v) = detCLM2 L • v := by
  rw [clm2_apply_decomp]
  ext i; fin_cases i <;> simp [adj2, detCLM2] <;> ring

/-- Explicit Cramer inverse of `L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)` applied to `v`. -/
noncomputable def inv2 (L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) (v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (detCLM2 L)⁻¹ • adj2 L v

lemma apply_inv2 {L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)} (hdet : L.toLinearMap.det ≠ 0) (v : Fin 2 → ℝ) :
    L (inv2 L v) = v := by
  unfold inv2
  rw [map_smul, apply_adj2, smul_smul, detCLM2_eq_det, inv_mul_cancel₀ hdet, one_smul]

lemma inv2_apply {L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)} (hdet : L.toLinearMap.det ≠ 0) (v : Fin 2 → ℝ) :
    inv2 L (L v) = v := by
  unfold inv2
  rw [adj2_apply, smul_smul, detCLM2_eq_det, inv_mul_cancel₀ hdet, one_smul]

/-- Continuous linear equivalence associated to an invertible `2 × 2` continuous linear map. -/
noncomputable def cle2OfDetNeZero (L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))
    (hdet : L.toLinearMap.det ≠ 0) : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ) :=
  { toFun := L
    invFun := inv2 L
    map_add' := L.map_add
    map_smul' := L.map_smul
    left_inv := inv2_apply hdet
    right_inv := apply_inv2 hdet
    continuous_toFun := L.continuous
    continuous_invFun := by
      unfold inv2 adj2
      refine Continuous.smul (continuous_const (y := (detCLM2 L)⁻¹)) ?_
      rw [continuous_pi_iff]; intro idx; fin_cases idx
      · exact (continuous_const.mul (continuous_apply 0)).sub (continuous_const.mul (continuous_apply 1))
      · exact (continuous_const.mul (continuous_apply 0)).add (continuous_const.mul (continuous_apply 1)) }

/-- Lift an element of `AddCircle (2π)` to a real representative. -/
noncomputable def addCircleLift (x : AddCircle (2 * Real.pi)) : ℝ :=
  Classical.choose (QuotientAddGroup.mk_surjective x)

lemma addCircleLift_mk (x : AddCircle (2 * Real.pi)) :
    (addCircleLift x : AddCircle (2 * Real.pi)) = x :=
  Classical.choose_spec (QuotientAddGroup.mk_surjective x)

/-- Every complex number has a square root in `ℂ`. -/
lemma complex_exists_sq (z : ℂ) : ∃ w : ℂ, w ^ 2 = z := by
  set r : ℝ := ‖z‖
  have hr_ge : |z.re| ≤ r := Complex.abs_re_le_norm z
  have h1_nn : 0 ≤ (r + z.re) / 2 := by linarith [(abs_le.mp hr_ge).1]
  have h2_nn : 0 ≤ (r - z.re) / 2 := by linarith [(abs_le.mp hr_ge).2]
  set a : ℝ := Real.sqrt ((r + z.re) / 2)
  set b : ℝ := if 0 ≤ z.im then Real.sqrt ((r - z.re) / 2) else -Real.sqrt ((r - z.re) / 2)
  refine ⟨⟨a, b⟩, ?_⟩
  have ha2 : a * a = (r + z.re) / 2 := Real.mul_self_sqrt h1_nn
  have hb2 : b * b = (r - z.re) / 2 := by
    dsimp only [b]; split_ifs <;> simp only [neg_mul_neg, Real.mul_self_sqrt h2_nn]
  have hab2 : (2 * a * b) ^ 2 = z.im ^ 2 := by
    have hnorm : r ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      have := Complex.sq_norm z; rw [Complex.normSq_apply] at this; linarith
    have hmul : (2 * a * b) ^ 2 = 4 * (a * a) * (b * b) := by ring
    rw [hmul, ha2, hb2]; linarith
  have hab : 2 * a * b = z.im := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hab2 with h | h
    · exact h
    · by_cases him : 0 ≤ z.im
      · have hnn : 0 ≤ 2 * a * b := by
          dsimp only [b]; rw [if_pos him]; positivity
        linarith
      · have hnp : 2 * a * b ≤ 0 := by
          dsimp only [b]; rw [if_neg him]; have : 0 ≤ a * Real.sqrt ((r - z.re) / 2) := by positivity
          linarith
        linarith
  apply Complex.ext
  · simp [sq, Complex.mul_re, ha2, hb2]; ring
  · simp [sq, Complex.mul_im]; linarith

lemma analyticAt_inv2_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {g : E → (Fin 2 → ℝ)} {X : E → (Fin 2 → ℝ)} {x : E}
    (hf : AnalyticAt ℝ f (g x)) (hg : AnalyticAt ℝ g x) (hX : AnalyticAt ℝ X x)
    (hdet : (fderiv ℝ f (g x)).toLinearMap.det ≠ 0) :
    AnalyticAt ℝ (fun p => inv2 (fderiv ℝ f (g p)) (X p)) x := by
  have hdf : AnalyticAt ℝ (fun p => fderiv ℝ f (g p)) x := hf.fderiv.comp hg
  have hentry : ∀ (e : Fin 2 → ℝ) (idx : Fin 2),
      AnalyticAt ℝ (fun p => fderiv ℝ f (g p) e idx) x := fun e idx => by
    have hev : AnalyticAt ℝ (fun L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) => L e idx) (fderiv ℝ f (g x)) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) idx).comp
        (ContinuousLinearMap.apply ℝ (Fin 2 → ℝ) e)).analyticAt _
    exact AnalyticAt.comp (g := fun L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) => L e idx)
      (f := fun p => fderiv ℝ f (g p)) hev hdf
  have hX0 : AnalyticAt ℝ (fun p => X p 0) x :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).analyticAt _).comp hX
  have hX1 : AnalyticAt ℝ (fun p => X p 1) x :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).analyticAt _).comp hX
  have hdet_an : AnalyticAt ℝ (fun p => detCLM2 (fderiv ℝ f (g p))) x :=
    ((hentry ![1, 0] 0).mul (hentry ![0, 1] 1)).sub ((hentry ![0, 1] 0).mul (hentry ![1, 0] 1))
  have hadj_an : AnalyticAt ℝ (fun p => adj2 (fderiv ℝ f (g p)) (X p)) x :=
    analyticAt_fin2
      (((hentry ![0, 1] 1).mul hX0).sub ((hentry ![0, 1] 0).mul hX1))
      ((((hentry ![1, 0] 1).neg).mul hX0).add ((hentry ![1, 0] 0).mul hX1))
  have hdet_ne : detCLM2 (fderiv ℝ f (g x)) ≠ 0 := by rw [detCLM2_eq_det]; exact hdet
  exact (hdet_an.inv hdet_ne).smul hadj_an

lemma analyticAt_clm2_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : E → (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)} {v : E → (Fin 2 → ℝ)} {x : E}
    (hL : AnalyticAt ℝ L x) (hv : AnalyticAt ℝ v x) :
    AnalyticAt ℝ (fun p => L p (v p)) x := by
  have heq : (fun p => L p (v p)) = fun p =>
      ![v p 0 * L p ![1, 0] 0 + v p 1 * L p ![0, 1] 0,
        v p 0 * L p ![1, 0] 1 + v p 1 * L p ![0, 1] 1] := by
    funext p
    rw [clm2_apply_decomp (L p) (v p)]
    ext idx; fin_cases idx <;> simp
  rw [heq]
  have hent : ∀ (e : Fin 2 → ℝ) (idx : Fin 2), AnalyticAt ℝ (fun p => L p e idx) x := fun e idx =>
    AnalyticAt.comp (g := fun M : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) => M e idx) (f := L)
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) idx).comp
        (ContinuousLinearMap.apply ℝ (Fin 2 → ℝ) e)).analyticAt _) hL
  have hv0 : AnalyticAt ℝ (fun p => v p 0) x :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).analyticAt _).comp hv
  have hv1 : AnalyticAt ℝ (fun p => v p 1) x :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).analyticAt _).comp hv
  exact analyticAt_fin2
    ((hv0.mul (hent ![1, 0] 0)).add (hv1.mul (hent ![0, 1] 0)))
    ((hv0.mul (hent ![1, 0] 1)).add (hv1.mul (hent ![0, 1] 1)))

/-! ## 3. Shared helpers for torus vector fields and finite bad-locus avoidance -/

/-- Extract the global `2π`-periodic vector field of an `AnalyticVectorField T2` on a
standard 2-torus. -/
noncomputable def torusGlobalVec {T2 : RealAnalyticSurface}
    (eT : T2.carrier ≃ₜ Torus2Carrier) (X : AnalyticVectorField T2) (p : ℝ × ℝ) : Fin 2 → ℝ :=
  let q := projT T2 eT p
  let hcov : ∃ i : T2.idx, q ∈ T2.dom i := Set.mem_iUnion.mp (by rw [T2.cover]; exact mem_univ q)
  X.localVec (Classical.choose hcov) (T2.toFun (Classical.choose hcov) q)

lemma torusGlobalVec_eq_localVec {T2 : RealAnalyticSurface}
    {eT : T2.carrier ≃ₜ Torus2Carrier}
    (heT : ∀ i, ∀ u ∈ T2.target i,
      eT (T2.invFun i u) = ((u 0 : AddCircle (2 * Real.pi)), (u 1 : AddCircle (2 * Real.pi))))
    (X : AnalyticVectorField T2) (i : T2.idx) {u : Fin 2 → ℝ} (hu : u ∈ T2.target i) :
    torusGlobalVec eT X (u 0, u 1) = X.localVec i u := by
  unfold torusGlobalVec
  have hq : projT T2 eT (u 0, u 1) = T2.invFun i u := by
    unfold projT; rw [← heT i u hu, eT.symm_apply_apply]
  set hcov : ∃ j : T2.idx, projT T2 eT (u 0, u 1) ∈ T2.dom j :=
    Set.mem_iUnion.mp (by rw [T2.cover]; exact mem_univ _)
  set j := Classical.choose hcov
  have hj : projT T2 eT (u 0, u 1) ∈ T2.dom j := Classical.choose_spec hcov
  have hu_trans : u ∈ T2.transDom i j := ⟨hu, by change T2.invFun i u ∈ T2.dom j; rw [← hq]; exact hj⟩
  have hcomp := X.compat i j u hu_trans
  rw [standardTorus2_fderiv_trans heT i j hu_trans, ContinuousLinearMap.id_apply] at hcomp
  unfold RealAnalyticManifold.trans at hcomp
  rw [← hq] at hcomp
  exact hcomp

lemma torusGlobalVec_continuous_bounded {T2 : RealAnalyticSurface}
    {eT : T2.carrier ≃ₜ Torus2Carrier}
    (heT : ∀ i, ∀ u ∈ T2.target i,
      eT (T2.invFun i u) = ((u 0 : AddCircle (2 * Real.pi)), (u 1 : AddCircle (2 * Real.pi))))
    (X : AnalyticVectorField T2) :
    ∃ V > 0, ∀ (i : T2.idx) (u : Fin 2 → ℝ), u ∈ T2.target i → ‖X.localVec i u‖ ≤ V := by
  -- `q ↦ torusGlobalVec eT X (eT q)` is continuous on compact `T2.carrier`:
  let g : T2.carrier → Fin 2 → ℝ := fun q =>
    let hcov : ∃ i : T2.idx, q ∈ T2.dom i := Set.mem_iUnion.mp (by rw [T2.cover]; exact mem_univ q)
    X.localVec (Classical.choose hcov) (T2.toFun (Classical.choose hcov) q)
  have hg_eq : ∀ (i : T2.idx) (q : T2.carrier), q ∈ T2.dom i → g q = X.localVec i (T2.toFun i q) := by
    intro i q hq
    have h1 := torusGlobalVec_eq_localVec heT X i (T2.mapsTo_toFun i hq)
    have hp : projT T2 eT (T2.toFun i q 0, T2.toFun i q 1) = q := by
      unfold projT; rw [← heT i _ (T2.mapsTo_toFun i hq), eT.symm_apply_apply, T2.left_inv i hq]
    unfold torusGlobalVec at h1
    simpa [g, hp] using h1
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]; intro q
    obtain ⟨i, hi⟩ : ∃ i : T2.idx, q ∈ T2.dom i := Set.mem_iUnion.mp (by rw [T2.cover]; exact mem_univ q)
    have hev : g =ᶠ[𝓝 q] fun r => X.localVec i (T2.toFun i r) := by
      filter_upwards [(T2.dom_open i).mem_nhds hi] with r hr
      exact hg_eq i r hr
    have hc : ContinuousAt (fun r => X.localVec i (T2.toFun i r)) q :=
      ContinuousAt.comp (g := X.localVec i) (f := T2.toFun i)
        (X.analytic i _ (T2.mapsTo_toFun i hi)).continuousAt
        ((T2.toFun_cont i).continuousAt ((T2.dom_open i).mem_nhds hi))
    exact hc.congr hev.symm
  have hne : (Set.univ : Set T2.carrier).Nonempty := ⟨eT.symm (0, 0), mem_univ _⟩
  obtain ⟨qmax, _, hqmax⟩ := isCompact_univ.exists_isMaxOn hne hg_cont.norm.continuousOn
  refine ⟨‖g qmax‖ + 1, by positivity, fun i u hu => ?_⟩
  have hq : T2.invFun i u ∈ T2.dom i := T2.mapsTo_invFun i hu
  have heq : X.localVec i u = g (T2.invFun i u) := by
    rw [hg_eq i _ hq, T2.right_inv i hu]
  rw [heq]
  have hle : ‖g (T2.invFun i u)‖ ≤ ‖g qmax‖ := hqmax (mem_univ (T2.invFun i u))
  linarith

/-- Any `2π`-periodic `C¹` function `H : (Fin 2 → ℝ) → E` composed with an integral curve `γ`
of `X : AnalyticVectorField T2` is globally Lipschitz on `ℝ`. -/
lemma torus_periodic_comp_integralCurve_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T2 : RealAnalyticSurface} {eT : T2.carrier ≃ₜ Torus2Carrier}
    (heT : ∀ i, ∀ u ∈ T2.target i,
      eT (T2.invFun i u) = ((u 0 : AddCircle (2 * Real.pi)), (u 1 : AddCircle (2 * Real.pi))))
    (H : (Fin 2 → ℝ) → E) (hH_diff : ContDiff ℝ 1 H)
    (hH_per : ∀ (u : Fin 2 → ℝ) (k₁ k₂ : ℤ),
      H ![u 0 + (k₁ : ℝ) * (2 * Real.pi), u 1 + (k₂ : ℝ) * (2 * Real.pi)] = H u)
    (X : AnalyticVectorField T2) :
    ∃ L > 0, ∀ (γ : ℝ → T2.carrier), IsIntegralCurve X γ →
      let g : ℝ → E := fun t => H ![addCircleLift (eT (γ t)).1, addCircleLift (eT (γ t)).2]
      (∀ t, ContinuousAt g t) ∧
      ∀ t₁ t₂ : ℝ, ‖g t₁ - g t₂‖ ≤ L * |t₁ - t₂| := by
  -- `‖fderiv ℝ H u‖` is continuous and `2π`-periodic, hence bounded by `Lh` on `ℝ²`:
  have hfderiv_cont : Continuous (fun p : ℝ × ℝ => ‖fderiv ℝ H ![p.1, p.2]‖) := by
    have h1 : Continuous (fderiv ℝ H) := hH_diff.continuous_fderiv (by norm_num)
    have h2 : Continuous (fun p : ℝ × ℝ => (![p.1, p.2] : Fin 2 → ℝ)) := by
      rw [continuous_pi_iff]; intro idx; fin_cases idx
      · exact continuous_fst
      · exact continuous_snd
    exact (h1.comp h2).norm
  have hcomp : IsCompact (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
    isCompact_Icc.prod isCompact_Icc
  have hne : (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi)).Nonempty :=
    ⟨(0, 0), ⟨⟨le_rfl, by positivity⟩, ⟨le_rfl, by positivity⟩⟩⟩
  obtain ⟨pmax, _, hpmax⟩ := hcomp.exists_isMaxOn hne hfderiv_cont.continuousOn
  set Lh : ℝ := ‖fderiv ℝ H ![pmax.1, pmax.2]‖ + 1
  have hLh_pos : 0 < Lh := by positivity
  have hH_fderiv_le : ∀ u : Fin 2 → ℝ, ‖fderiv ℝ H u‖ ≤ Lh := by
    intro u
    set k₁ : ℤ := ⌊u 0 / (2 * Real.pi)⌋
    set k₂ : ℤ := ⌊u 1 / (2 * Real.pi)⌋
    set v : Fin 2 → ℝ := ![modTwoPi (u 0), modTwoPi (u 1)]
    have hshift : ∀ w : Fin 2 → ℝ, H (w + ![(k₁ : ℝ) * (2 * Real.pi), (k₂ : ℝ) * (2 * Real.pi)]) = H w := by
      intro w
      have hw : w + ![(k₁ : ℝ) * (2 * Real.pi), (k₂ : ℝ) * (2 * Real.pi)] =
          ![w 0 + (k₁ : ℝ) * (2 * Real.pi), w 1 + (k₂ : ℝ) * (2 * Real.pi)] := by
        ext idx; fin_cases idx <;> simp
      rw [hw, hH_per]
    have hu_eq : u = v + ![(k₁ : ℝ) * (2 * Real.pi), (k₂ : ℝ) * (2 * Real.pi)] := by
      ext idx; fin_cases idx <;> simp [v, modTwoPi, k₁, k₂]
    have hd1 : HasFDerivAt (fun w => H (w + ![(k₁ : ℝ) * (2 * Real.pi), (k₂ : ℝ) * (2 * Real.pi)]))
        (fderiv ℝ H u) v := by
      have h1 : HasFDerivAt H (fderiv ℝ H u) (v + ![(k₁ : ℝ) * (2 * Real.pi), (k₂ : ℝ) * (2 * Real.pi)]) :=
        hu_eq ▸ (hH_diff.differentiable (by norm_num) u).hasFDerivAt
      simpa [Function.comp_def] using h1.comp v ((hasFDerivAt_id v).add_const _)
    have hd2 : HasFDerivAt H (fderiv ℝ H v) v := (hH_diff.differentiable (by norm_num) v).hasFDerivAt
    have hfeq : fderiv ℝ H u = fderiv ℝ H v := by
      have hfun : (fun w => H (w + ![(k₁ : ℝ) * (2 * Real.pi), (k₂ : ℝ) * (2 * Real.pi)])) = H :=
        funext hshift
      rw [hfun] at hd1
      exact hd1.unique hd2
    rw [hfeq]
    have hv_mem : (modTwoPi (u 0), modTwoPi (u 1)) ∈
        Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi) :=
      ⟨⟨(modTwoPi_mem (u 0)).1, le_of_lt (modTwoPi_mem (u 0)).2⟩,
       ⟨(modTwoPi_mem (u 1)).1, le_of_lt (modTwoPi_mem (u 1)).2⟩⟩
    have hle : ‖fderiv ℝ H ![modTwoPi (u 0), modTwoPi (u 1)]‖ ≤ ‖fderiv ℝ H ![pmax.1, pmax.2]‖ :=
      hpmax hv_mem
    dsimp only [v, Lh]
    linarith
  obtain ⟨V, hV_pos, hV⟩ := torusGlobalVec_continuous_bounded heT X
  refine ⟨Lh * V, mul_pos hLh_pos hV_pos, fun γ hγ => ?_⟩
  let g : ℝ → E := fun t => H ![addCircleLift (eT (γ t)).1, addCircleLift (eT (γ t)).2]
  have hg_eq_chart : ∀ (i : T2.idx) (t : ℝ), γ t ∈ T2.dom i → g t = H (T2.toFun i (γ t)) := by
    intro i t ht
    have heq_t2 : ((T2.toFun i (γ t) 0 : AddCircle (2 * Real.pi)),
        (T2.toFun i (γ t) 1 : AddCircle (2 * Real.pi))) =
        ((addCircleLift (eT (γ t)).1 : AddCircle (2 * Real.pi)),
         (addCircleLift (eT (γ t)).2 : AddCircle (2 * Real.pi))) := by
      rw [← heT i _ (T2.mapsTo_toFun i ht), T2.left_inv i ht]
      ext <;> simp [addCircleLift_mk]
    obtain ⟨k₁, hk₁⟩ := (modTwoPi_eq_iff_addCircle _ _).mp (congrArg Prod.fst heq_t2)
    obtain ⟨k₂, hk₂⟩ := (modTwoPi_eq_iff_addCircle _ _).mp (congrArg Prod.snd heq_t2)
    have hu : T2.toFun i (γ t) =
        ![addCircleLift (eT (γ t)).1 + (k₁ : ℝ) * (2 * Real.pi),
          addCircleLift (eT (γ t)).2 + (k₂ : ℝ) * (2 * Real.pi)] := by
      ext idx; fin_cases idx <;> simp [hk₁, hk₂]
    dsimp only [g]; rw [hu]
    exact (hH_per ![addCircleLift (eT (γ t)).1, addCircleLift (eT (γ t)).2] k₁ k₂).symm
  have hg_deriv : ∀ t : ℝ, ∃ d : E, HasDerivAt g d t ∧ ‖d‖ ≤ Lh * V := by
    intro t
    obtain ⟨i, hi⟩ : ∃ i : T2.idx, γ t ∈ T2.dom i := Set.mem_iUnion.mp (by rw [T2.cover]; exact mem_univ _)
    have hev : g =ᶠ[𝓝 t] fun s => H (T2.toFun i (γ s)) := by
      filter_upwards [hγ.1.continuousAt.preimage_mem_nhds ((T2.dom_open i).mem_nhds hi)] with s hs
      exact hg_eq_chart i s hs
    have hd1 : HasDerivAt (fun s => H (T2.toFun i (γ s)))
        (fderiv ℝ H (T2.toFun i (γ t)) (X.localVec i (T2.toFun i (γ t)))) t :=
      (hH_diff.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t (hγ.2 t i hi)
    refine ⟨_, hd1.congr_of_eventuallyEq hev, ?_⟩
    calc ‖fderiv ℝ H (T2.toFun i (γ t)) (X.localVec i (T2.toFun i (γ t)))‖
        ≤ ‖fderiv ℝ H (T2.toFun i (γ t))‖ * ‖X.localVec i (T2.toFun i (γ t))‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ Lh * V := mul_le_mul (hH_fderiv_le _) (hV i _ (T2.mapsTo_toFun i hi)) (norm_nonneg _) (le_of_lt hLh_pos)
  refine ⟨fun t => (Classical.choose_spec (hg_deriv t)).1.continuousAt, fun t₁ t₂ => ?_⟩
  have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g)
    (f' := fun t => Classical.choose (hg_deriv t)) (s := Set.univ) (C := Lh * V)
    (fun t _ => (Classical.choose_spec (hg_deriv t)).1.hasDerivWithinAt)
    (fun t _ => (Classical.choose_spec (hg_deriv t)).2) convex_univ (mem_univ t₂) (mem_univ t₁)
  simpa [Real.norm_eq_abs] using hlip

/-- Any `2π`-periodic `C¹` map `H : (Fin 2 → ℝ) → E` is globally Lipschitz. -/
lemma periodic_c1_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : (Fin 2 → ℝ) → E) (hH_diff : ContDiff ℝ 1 H)
    (hH_per : ∀ (u : Fin 2 → ℝ) (k₁ k₂ : ℤ),
      H ![u 0 + (k₁ : ℝ) * (2 * Real.pi), u 1 + (k₂ : ℝ) * (2 * Real.pi)] = H u) :
    ∃ K : NNReal, LipschitzWith K H := by
  have hfderiv_cont : Continuous (fun p : ℝ × ℝ => ‖fderiv ℝ H ![p.1, p.2]‖) := by
    have h1 : Continuous (fderiv ℝ H) := hH_diff.continuous_fderiv (by norm_num)
    have h2 : Continuous (fun p : ℝ × ℝ => (![p.1, p.2] : Fin 2 → ℝ)) := by
      rw [continuous_pi_iff]; intro idx; fin_cases idx
      · exact continuous_fst
      · exact continuous_snd
    exact (h1.comp h2).norm
  have hcomp_sq : IsCompact (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
    isCompact_Icc.prod isCompact_Icc
  have hne_sq : (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi)).Nonempty :=
    ⟨(0, 0), ⟨⟨le_rfl, by positivity⟩, ⟨le_rfl, by positivity⟩⟩⟩
  obtain ⟨pmax, _, hpmax⟩ := hcomp_sq.exists_isMaxOn hne_sq hfderiv_cont.continuousOn
  refine ⟨⟨‖fderiv ℝ H ![pmax.1, pmax.2]‖ + 1, by positivity⟩, ?_⟩
  refine lipschitzWith_of_nnNorm_fderiv_le (hH_diff.differentiable (by norm_num)) fun u => ?_
  change ‖fderiv ℝ H u‖ ≤ ‖fderiv ℝ H ![pmax.1, pmax.2]‖ + 1
  set k₁ : ℤ := ⌊u 0 / (2 * Real.pi)⌋
  set k₂ : ℤ := ⌊u 1 / (2 * Real.pi)⌋
  set w : Fin 2 → ℝ := ![modTwoPi (u 0), modTwoPi (u 1)]
  have hu_eq : u = w + ![(k₁ : ℝ) * (2 * Real.pi), (k₂ : ℝ) * (2 * Real.pi)] := by
    ext idx; fin_cases idx <;> simp [w, modTwoPi, k₁, k₂]
  have hd1 : HasFDerivAt (fun z => H (z + ![(k₁ : ℝ) * (2 * Real.pi), (k₂ : ℝ) * (2 * Real.pi)]))
      (fderiv ℝ H u) w := by
    have h1 : HasFDerivAt H (fderiv ℝ H u) (w + ![(k₁ : ℝ) * (2 * Real.pi), (k₂ : ℝ) * (2 * Real.pi)]) :=
      hu_eq ▸ (hH_diff.differentiable (by norm_num) u).hasFDerivAt
    simpa [Function.comp_def] using h1.comp w ((hasFDerivAt_id w).add_const _)
  have hfun : (fun z => H (z + ![(k₁ : ℝ) * (2 * Real.pi), (k₂ : ℝ) * (2 * Real.pi)])) = H := by
    funext z
    have hz : z + ![(k₁ : ℝ) * (2 * Real.pi), (k₂ : ℝ) * (2 * Real.pi)] =
        ![z 0 + (k₁ : ℝ) * (2 * Real.pi), z 1 + (k₂ : ℝ) * (2 * Real.pi)] := by
      ext idx; fin_cases idx <;> simp
    rw [hz, hH_per]
  rw [hfun] at hd1
  have hfeq : fderiv ℝ H u = fderiv ℝ H w :=
    hd1.unique (hH_diff.differentiable (by norm_num) w).hasFDerivAt
  rw [hfeq]
  have hw_mem : (modTwoPi (u 0), modTwoPi (u 1)) ∈ Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi) :=
    ⟨⟨(modTwoPi_mem _).1, le_of_lt (modTwoPi_mem _).2⟩, ⟨(modTwoPi_mem _).1, le_of_lt (modTwoPi_mem _).2⟩⟩
  have hle : ‖fderiv ℝ H ![modTwoPi (u 0), modTwoPi (u 1)]‖ ≤ ‖fderiv ℝ H ![pmax.1, pmax.2]‖ :=
    hpmax hw_mem
  dsimp only [w]; linarith

set_option maxHeartbeats 800000 in
/-- Continuous dependence on initial conditions for integral curves of an analytic vector
field `X` on a standard 2-torus `T2`, via global Lipschitz Grönwall estimate on `ℝ²`. -/
lemma torus_integralCurve_continuous_init {T2 : RealAnalyticSurface}
    {eT : T2.carrier ≃ₜ Torus2Carrier}
    (heT : ∀ i, ∀ u ∈ T2.target i,
      eT (T2.invFun i u) = ((u 0 : AddCircle (2 * Real.pi)), (u 1 : AddCircle (2 * Real.pi))))
    (X : AnalyticVectorField T2) {I : Set ℝ} {γ : ℝ → ℝ → T2.carrier}
    (hγ_ic : ∀ s ∈ I, IsIntegralCurve X (γ s))
    (hγ_init : ContinuousOn (fun s => γ s 0) I) :
    ContinuousOn (fun p : ℝ × ℝ => γ p.1 p.2) (I ×ˢ Ici (0 : ℝ)) := by
  -- Build global `2π`-periodic `C¹` vector field `v : (Fin 2 → ℝ) → (Fin 2 → ℝ)` representing `X`:
  let v : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun u => torusGlobalVec eT X (u 0, u 1)
  have hv_per : ∀ (u : Fin 2 → ℝ) (k₁ k₂ : ℤ),
      v ![u 0 + (k₁ : ℝ) * (2 * Real.pi), u 1 + (k₂ : ℝ) * (2 * Real.pi)] = v u := by
    intro u k₁ k₂
    unfold v torusGlobalVec
    have hproj : projT T2 eT (u 0 + (k₁ : ℝ) * (2 * Real.pi), u 1 + (k₂ : ℝ) * (2 * Real.pi)) =
        projT T2 eT (u 0, u 1) :=
      (projT_eq_iff T2 eT _ _).mpr ⟨k₁, k₂, rfl, rfl⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hproj]
  have hv_diff : ContDiff ℝ 1 v := by
    rw [contDiff_iff_contDiffAt]; intro u
    obtain ⟨i, hi⟩ : ∃ i : T2.idx, projT T2 eT (u 0, u 1) ∈ T2.dom i :=
      Set.mem_iUnion.mp (by rw [T2.cover]; exact mem_univ _)
    set u₀ := T2.toFun i (projT T2 eT (u 0, u 1))
    have hu₀ : u₀ ∈ T2.target i := T2.mapsTo_toFun i hi
    have hproj_eq : projT T2 eT (u₀ 0, u₀ 1) = projT T2 eT (u 0, u 1) := by
      change eT.symm ((u₀ 0 : AddCircle (2 * Real.pi)), (u₀ 1 : AddCircle (2 * Real.pi))) = _
      rw [← heT i _ hu₀, eT.symm_apply_apply]; dsimp only [u₀]; exact T2.left_inv i hi
    obtain ⟨k₁, k₂, hk₁, hk₂⟩ := (projT_eq_iff T2 eT _ _).mp hproj_eq
    dsimp only at hk₁ hk₂
    have hev : v =ᶠ[𝓝 u] fun w => X.localVec i (w + ![(k₁ : ℝ) * (2 * Real.pi), (k₂ : ℝ) * (2 * Real.pi)]) := by
      have hopen : IsOpen ((fun w : Fin 2 → ℝ => w + ![(k₁ : ℝ) * (2 * Real.pi), (k₂ : ℝ) * (2 * Real.pi)]) ⁻¹' T2.target i) :=
        (T2.target_open i).preimage (continuous_id.add continuous_const)
      have hu_mem : u + ![(k₁ : ℝ) * (2 * Real.pi), (k₂ : ℝ) * (2 * Real.pi)] ∈ T2.target i := by
        have : u + ![(k₁ : ℝ) * (2 * Real.pi), (k₂ : ℝ) * (2 * Real.pi)] = u₀ := by
          ext idx; fin_cases idx <;> simp [hk₁, hk₂]
        rw [this]; exact hu₀
      filter_upwards [hopen.mem_nhds hu_mem] with w hw
      have h1 := torusGlobalVec_eq_localVec heT X i hw
      have hw_eq : (w + ![(k₁ : ℝ) * (2 * Real.pi), (k₂ : ℝ) * (2 * Real.pi)]) =
          ![w 0 + (k₁ : ℝ) * (2 * Real.pi), w 1 + (k₂ : ℝ) * (2 * Real.pi)] := by
        ext idx; fin_cases idx <;> simp
      rw [← h1]
      dsimp only [v]
      have := hv_per w k₁ k₂
      simpa [v, hw_eq] using this.symm
    have hcd : ContDiffAt ℝ 1 (fun w : Fin 2 → ℝ => X.localVec i (w + ![(k₁ : ℝ) * (2 * Real.pi), (k₂ : ℝ) * (2 * Real.pi)])) u :=
      ((X.analytic i _ (by
        have : u + ![(k₁ : ℝ) * (2 * Real.pi), (k₂ : ℝ) * (2 * Real.pi)] = u₀ := by
          ext idx; fin_cases idx <;> simp [hk₁, hk₂]
        rw [this]; exact hu₀)).contDiffAt.of_le le_top).comp u (contDiffAt_id.add contDiffAt_const)
    exact hcd.congr_of_eventuallyEq hev
  -- Global Lipschitz constant `K` for `v` on `Fin 2 → ℝ`:
  obtain ⟨K, hv_lip⟩ := periodic_c1_lipschitz v hv_diff hv_per
  -- Lift any integral curve `η` of `X` from any lift `u₀` of `η 0`: `Γ t = u₀ + ∫_0^t v_of (η τ) dτ`:
  have hlift_plane : ∀ (η : ℝ → T2.carrier) (u₀ : Fin 2 → ℝ), IsIntegralCurve X η →
      projT T2 eT (u₀ 0, u₀ 1) = η 0 →
      ∃ Γ : ℝ → Fin 2 → ℝ, Γ 0 = u₀ ∧ (∀ t, HasDerivAt Γ (v (Γ t)) t) ∧
        ∀ t, projT T2 eT (Γ t 0, Γ t 1) = η t := by
    intro η u₀ hη hu₀
    let g : ℝ → Fin 2 → ℝ := fun t =>
      let hcov : ∃ i : T2.idx, η t ∈ T2.dom i := Set.mem_iUnion.mp (by rw [T2.cover]; exact mem_univ _)
      X.localVec (Classical.choose hcov) (T2.toFun (Classical.choose hcov) (η t))
    have hg_eq : ∀ (i : T2.idx) (t : ℝ), η t ∈ T2.dom i → g t = X.localVec i (T2.toFun i (η t)) := by
      intro i t ht
      have h1 := torusGlobalVec_eq_localVec heT X i (T2.mapsTo_toFun i ht)
      have hp : projT T2 eT (T2.toFun i (η t) 0, T2.toFun i (η t) 1) = η t := by
        change eT.symm ((T2.toFun i (η t) 0 : AddCircle (2 * Real.pi)), (T2.toFun i (η t) 1 : AddCircle (2 * Real.pi))) = η t
        rw [← heT i _ (T2.mapsTo_toFun i ht), eT.symm_apply_apply, T2.left_inv i ht]
      unfold torusGlobalVec at h1; simpa [g, hp] using h1
    have hg_cont : Continuous g := by
      rw [continuous_iff_continuousAt]; intro t
      obtain ⟨i, hi⟩ : ∃ i : T2.idx, η t ∈ T2.dom i := Set.mem_iUnion.mp (by rw [T2.cover]; exact mem_univ _)
      have hev : g =ᶠ[𝓝 t] fun r => X.localVec i (T2.toFun i (η r)) := by
        filter_upwards [hη.1.continuousAt.preimage_mem_nhds ((T2.dom_open i).mem_nhds hi)] with r hr
        exact hg_eq i r hr
      have hc : ContinuousAt (fun r => X.localVec i (T2.toFun i (η r))) t :=
        ContinuousAt.comp (g := X.localVec i) (f := fun r => T2.toFun i (η r))
          (X.analytic i _ (T2.mapsTo_toFun i hi)).continuousAt
          (ContinuousAt.comp (g := T2.toFun i) (f := η)
            ((T2.toFun_cont i).continuousAt ((T2.dom_open i).mem_nhds hi)) hη.1.continuousAt)
      exact hc.congr hev.symm
    let Γ : ℝ → Fin 2 → ℝ := fun t => u₀ + ∫ r in (0 : ℝ)..t, g r
    have hΓ0 : Γ 0 = u₀ := by dsimp only [Γ]; rw [intervalIntegral.integral_same, add_zero]
    have hΓ_deriv : ∀ t, HasDerivAt Γ (g t) t := fun t =>
      (intervalIntegral.integral_hasDerivAt_right
        (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 t)
        (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt).const_add u₀
    have hΓ_proj : ∀ t, projT T2 eT (Γ t 0, Γ t 1) = η t := by
      -- Show `S_eq := {t | projT (Γ t) = η t}` is clopen in connected `ℝ` and contains `0`:
      let S_eq : Set ℝ := {t : ℝ | projT T2 eT (Γ t 0, Γ t 1) = η t}
      have hΓ_cont : Continuous Γ := continuous_iff_continuousAt.mpr fun t => (hΓ_deriv t).continuousAt
      have hprojΓ_cont : Continuous (fun t => projT T2 eT (Γ t 0, Γ t 1)) :=
        (projT_continuous T2 eT).comp (((continuous_apply 0).comp hΓ_cont).prodMk ((continuous_apply 1).comp hΓ_cont))
      have hS_closed : IsClosed S_eq := isClosed_eq hprojΓ_cont hη.1
      have hS_open : IsOpen S_eq := by
        rw [Metric.isOpen_iff]; intro t₀ ht₀
        have ht₀_eq : projT T2 eT (Γ t₀ 0, Γ t₀ 1) = η t₀ := ht₀
        obtain ⟨i, hi⟩ : ∃ i : T2.idx, η t₀ ∈ T2.dom i := Set.mem_iUnion.mp (by rw [T2.cover]; exact mem_univ _)
        have hopen_t : IsOpen ({t | η t ∈ T2.dom i} ∩ {t | projT T2 eT (Γ t 0, Γ t 1) ∈ T2.dom i}) :=
          ((T2.dom_open i).preimage hη.1).inter ((T2.dom_open i).preimage hprojΓ_cont)
        obtain ⟨ε, hε_pos, hε⟩ := Metric.isOpen_iff.mp hopen_t t₀ ⟨hi, by change projT T2 eT (Γ t₀ 0, Γ t₀ 1) ∈ T2.dom i; rw [ht₀_eq]; exact hi⟩
        refine ⟨ε, hε_pos, fun t ht => ?_⟩
        -- On `ball t₀ ε` (convex!), `d(s) = T2.toFun i (projT (Γ s)) - T2.toFun i (η s)` has derivative `0` and `d t₀ = 0`:
        let d : ℝ → Fin 2 → ℝ := fun s => T2.toFun i (projT T2 eT (Γ s 0, Γ s 1)) - T2.toFun i (η s)
        have hd0 : ∀ s ∈ Metric.ball t₀ ε, HasDerivAt d 0 s := by
          intro s hs
          have hmem := hε hs
          have hd_g0 : HasDerivAt (fun r => Γ r 0) (g s 0) s :=
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).hasFDerivAt.comp_hasDerivAt s (hΓ_deriv s)
          have hd_g1 : HasDerivAt (fun r => Γ r 1) (g s 1) s :=
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).hasFDerivAt.comp_hasDerivAt s (hΓ_deriv s)
          have hd1 := hasDerivAt_T2_toFun_projT T2 eT heT i hmem.2 hd_g0 hd_g1
          have hvec : ![g s 0, g s 1] = g s := by ext idx; fin_cases idx <;> simp
          rw [hvec] at hd1
          have hd2 := hη.2 s i hmem.1
          rw [← hg_eq i s hmem.1] at hd2
          have hd_sub : HasDerivAt d (g s - g s) s := hd1.sub hd2
          simpa only [sub_self] using hd_sub
        have hd_const := (convex_ball t₀ ε).is_const_of_fderivWithin_eq_zero
          (fun s hs => (hd0 s hs).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            rw [fderivWithin_of_isOpen Metric.isOpen_ball hs, (hd0 s hs).hasFDerivAt.fderiv]
            ext; simp) ht (Metric.mem_ball_self hε_pos)
        have hdt0 : d t₀ = 0 := by dsimp only [d]; rw [ht₀_eq, sub_self]
        have hdt : T2.toFun i (projT T2 eT (Γ t 0, Γ t 1)) = T2.toFun i (η t) := sub_eq_zero.mp (hd_const.trans hdt0)
        have hmem_t := hε ht
        change projT T2 eT (Γ t 0, Γ t 1) = η t
        rw [← T2.left_inv i hmem_t.2, hdt, T2.left_inv i hmem_t.1]
      have hS_univ : S_eq = Set.univ := isClopen_iff.mp ⟨hS_closed, hS_open⟩ |>.resolve_left
        (Set.Nonempty.ne_empty ⟨0, by change projT T2 eT (Γ 0 0, Γ 0 1) = η 0; rw [hΓ0]; exact hu₀⟩)
      intro t; have htS : t ∈ S_eq := by rw [hS_univ]; exact mem_univ t
      exact htS
    refine ⟨Γ, hΓ0, fun t => ?_, hΓ_proj⟩
    have hg_v : g t = v (Γ t) := by
      obtain ⟨i, hi⟩ : ∃ i : T2.idx, η t ∈ T2.dom i := Set.mem_iUnion.mp (by rw [T2.cover]; exact mem_univ _)
      rw [hg_eq i t hi]
      have h1 := torusGlobalVec_eq_localVec heT X i (T2.mapsTo_toFun i hi)
      have hp : projT T2 eT (T2.toFun i (η t) 0, T2.toFun i (η t) 1) = projT T2 eT (Γ t 0, Γ t 1) := by
        rw [hΓ_proj t]
        change eT.symm ((T2.toFun i (η t) 0 : AddCircle (2 * Real.pi)), (T2.toFun i (η t) 1 : AddCircle (2 * Real.pi))) = η t
        rw [← heT i _ (T2.mapsTo_toFun i hi), eT.symm_apply_apply, T2.left_inv i hi]
      rw [← h1]
      dsimp only [v]; unfold torusGlobalVec; simp only [hp]
    simpa [hg_v] using hΓ_deriv t
  -- Now prove `ContinuousWithinAt` at any `(s₀, t₀) ∈ I ×ˢ Ici 0`:
  intro ⟨s₀, t₀⟩ ⟨hs₀, ht₀⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : T2.idx, γ s₀ 0 ∈ T2.dom i₀ := Set.mem_iUnion.mp (by rw [T2.cover]; exact mem_univ _)
  set u₀ := T2.toFun i₀ (γ s₀ 0)
  have hproj0 : projT T2 eT (u₀ 0, u₀ 1) = γ s₀ 0 := by
    change eT.symm ((u₀ 0 : AddCircle (2 * Real.pi)), (u₀ 1 : AddCircle (2 * Real.pi))) = γ s₀ 0
    rw [← heT i₀ _ (T2.mapsTo_toFun i₀ hi₀), eT.symm_apply_apply]; exact T2.left_inv i₀ hi₀
  obtain ⟨Γ₀, hΓ0_0, hΓ0_d, hΓ0_proj⟩ := hlift_plane (γ s₀) u₀ (hγ_ic s₀ hs₀) hproj0
  have hΓ0_cont : Continuous Γ₀ := continuous_iff_continuousAt.mpr fun t => (hΓ0_d t).continuousAt
  -- Pick neighborhood `V` of `γ s₀ t₀ = projT (Γ₀ t₀)` in `T2.carrier` and pull back to a ball around `Γ₀ t₀`:
  rw [ContinuousWithinAt, tendsto_nhds]
  intro V hV_open hV_mem
  have hpre_open : IsOpen ((fun u : Fin 2 → ℝ => projT T2 eT (u 0, u 1)) ⁻¹' V) :=
    hV_open.preimage ((projT_continuous T2 eT).comp ((continuous_apply 0).prodMk (continuous_apply 1)))
  obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.isOpen_iff.mp hpre_open (Γ₀ t₀) (by rw [mem_preimage, hΓ0_proj t₀]; exact hV_mem)
  -- Choose `δt ∈ (0, 1)` so `|t - t₀| < δt ⟹ dist (Γ₀ t) (Γ₀ t₀) < ε / 2`:
  obtain ⟨δt, hδt_pos, hδt⟩ := Metric.continuousAt_iff.mp hΓ0_cont.continuousAt (ε / 2) (half_pos hε_pos)
  set δt' := min δt 1
  have hδt'_pos : 0 < δt' := lt_min hδt_pos zero_lt_one
  -- Choose `U_s ∈ 𝓝[I] s₀` so `γ s 0 ∈ T2.dom i₀` and `dist (T2.toFun i₀ (γ s 0)) u₀ < (ε / 2) * exp (-(K * (t₀ + 1)))`:
  set η_u : ℝ := (ε / 2) * Real.exp (-((K : ℝ) * (t₀ + 1)))
  have hη_pos : 0 < η_u := by positivity
  have hcont_u : ContinuousWithinAt (fun s => T2.toFun i₀ (γ s 0)) I s₀ :=
    ContinuousAt.comp_continuousWithinAt ((T2.toFun_cont i₀).continuousAt ((T2.dom_open i₀).mem_nhds hi₀)) (hγ_init s₀ hs₀)
  have hmem_s1 : {s | γ s 0 ∈ T2.dom i₀} ∈ 𝓝[I] s₀ :=
    (hγ_init s₀ hs₀).preimage_mem_nhdsWithin ((T2.dom_open i₀).mem_nhds hi₀)
  have hmem_s2 : {s | dist (T2.toFun i₀ (γ s 0)) u₀ < η_u} ∈ 𝓝[I] s₀ :=
    Metric.tendsto_nhds.mp hcont_u.tendsto η_u hη_pos
  have hmem_s : I ∩ ({s | γ s 0 ∈ T2.dom i₀} ∩ {s | dist (T2.toFun i₀ (γ s 0)) u₀ < η_u}) ∈ 𝓝[I] s₀ :=
    Filter.inter_mem self_mem_nhdsWithin (Filter.inter_mem hmem_s1 hmem_s2)
  have hmem_t : Ici (0 : ℝ) ∩ Metric.ball t₀ δt' ∈ 𝓝[Ici (0 : ℝ)] t₀ :=
    Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Metric.ball_mem_nhds t₀ hδt'_pos))
  rw [nhdsWithin_prod_eq]
  filter_upwards [Filter.prod_mem_prod hmem_s hmem_t] with ⟨s, t⟩ ⟨⟨hsI, hsdom, hsdist⟩, ⟨ht0, htball⟩⟩
  set us := T2.toFun i₀ (γ s 0)
  have hprojs : projT T2 eT (us 0, us 1) = γ s 0 := by
    change eT.symm ((us 0 : AddCircle (2 * Real.pi)), (us 1 : AddCircle (2 * Real.pi))) = γ s 0
    rw [← heT i₀ _ (T2.mapsTo_toFun i₀ hsdom), eT.symm_apply_apply]; dsimp only [us]; exact T2.left_inv i₀ hsdom
  obtain ⟨Γs, hΓs_0, hΓs_d, hΓs_proj⟩ := hlift_plane (γ s) us (hγ_ic s hsI) hprojs
  have hΓs_cont : Continuous Γs := continuous_iff_continuousAt.mpr fun r => (hΓs_d r).continuousAt
  have ht_le : t ≤ t₀ + 1 := by
    have h1 : |t - t₀| < 1 := lt_of_lt_of_le (show |t - t₀| < δt' by simpa [Metric.mem_ball, Real.dist_eq] using htball) (min_le_right _ _)
    linarith [(abs_lt.mp h1).2]
  have hgron := dist_le_of_trajectories_ODE (v := fun _ => v) (fun _ => hv_lip)
    hΓs_cont.continuousOn (fun r _ => (hΓs_d r).hasDerivWithinAt)
    hΓ0_cont.continuousOn (fun r _ => (hΓ0_d r).hasDerivWithinAt)
    (a := 0) (b := t) (δ := dist us u₀) (by rw [hΓs_0, hΓ0_0]) t ⟨ht0, le_rfl⟩
  rw [sub_zero] at hgron
  have hexp_le : Real.exp ((K : ℝ) * t) ≤ Real.exp ((K : ℝ) * (t₀ + 1)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht_le K.2)
  have hdist_Γ : dist (Γs t) (Γ₀ t) < ε / 2 := by
    calc dist (Γs t) (Γ₀ t) ≤ dist us u₀ * Real.exp ((K : ℝ) * t) := hgron
      _ ≤ dist us u₀ * Real.exp ((K : ℝ) * (t₀ + 1)) := mul_le_mul_of_nonneg_left hexp_le dist_nonneg
      _ < η_u * Real.exp ((K : ℝ) * (t₀ + 1)) := mul_lt_mul_of_pos_right hsdist (Real.exp_pos _)
      _ = ε / 2 := by
          dsimp only [η_u]; rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hdist_t0 : dist (Γ₀ t) (Γ₀ t₀) < ε / 2 :=
    hδt (lt_of_lt_of_le htball (min_le_left _ _))
  have hdist_tot : dist (Γs t) (Γ₀ t₀) < ε := by
    calc dist (Γs t) (Γ₀ t₀) ≤ dist (Γs t) (Γ₀ t) + dist (Γ₀ t) (Γ₀ t₀) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hdist_Γ hdist_t0
      _ = ε := add_halves ε
  change γ s t ∈ V
  rw [← hΓs_proj t]
  exact hε_ball hdist_tot

/-- If a set `B ⊂ S.carrier` is finite and a vector field `X` has at least `N + B.toFinset.card`
hyperbolic periodic orbits, then at least `N` of them are completely disjoint from `B`. -/
lemma encard_hyperbolic_disjoint_finite {S : RealAnalyticSurface} {X : AnalyticVectorField S}
    {B : Set S.carrier} (hB : B.Finite) (N : ℕ)
    (hcard : ((N + hB.toFinset.card : ℕ) : ℕ∞) ≤
      {O : Set S.carrier | IsHyperbolicPeriodicOrbit X O}.encard) :
    (N : ℕ∞) ≤ {O : Set S.carrier | IsHyperbolicPeriodicOrbit X O ∧ Disjoint O B}.encard := by
  let All : Set (Set S.carrier) := {O | IsHyperbolicPeriodicOrbit X O}
  let Good : Set (Set S.carrier) := {O | IsHyperbolicPeriodicOrbit X O ∧ Disjoint O B}
  let Bad : Set (Set S.carrier) := {O | IsHyperbolicPeriodicOrbit X O ∧ ¬ Disjoint O B}
  have hAll_eq : All = Good ∪ Bad := by
    ext O; simp only [All, Good, Bad, mem_union, mem_setOf_eq]; tauto
  -- `Bad` injects into `B` by choosing a point `x ∈ O ∩ B` (since distinct periodic orbits are disjoint!):
  have hBad_le : Bad.encard ≤ (hB.toFinset.card : ℕ∞) := by
    have hpick : ∀ O ∈ Bad, ∃ x ∈ B, x ∈ O := by
      intro O hO
      have hO2 : ¬ Disjoint O B := hO.2
      rw [Set.not_disjoint_iff] at hO2
      obtain ⟨x, hxO, hxB⟩ := hO2
      exact ⟨x, hxB, hxO⟩
    let φ : Set S.carrier → S.carrier := fun O =>
      if h : O ∈ Bad then Classical.choose (hpick O h) else Classical.choice (inferInstance : Nonempty S.carrier)
    have hφ_maps : MapsTo φ Bad B := by
      intro O hO; dsimp only [φ]; rw [dif_pos hO]; exact (Classical.choose_spec (hpick O hO)).1
    have hφ_inj : Set.InjOn φ Bad := by
      intro O₁ hO₁ O₂ hO₂ hfeq
      dsimp only [φ] at hfeq; rw [dif_pos hO₁, dif_pos hO₂] at hfeq
      have hx1 : Classical.choose (hpick O₁ hO₁) ∈ O₁ := (Classical.choose_spec (hpick O₁ hO₁)).2
      have hx2 : Classical.choose (hpick O₁ hO₁) ∈ O₂ := hfeq ▸ (Classical.choose_spec (hpick O₂ hO₂)).2
      by_contra hne
      exact Set.disjoint_left.mp (periodicOrbits_disjoint hO₁.1.1.1 hO₂.1.1.1 hne) hx1 hx2
    calc Bad.encard = (φ '' Bad).encard := (hφ_inj.encard_image).symm
      _ ≤ B.encard := Set.encard_le_encard hφ_maps.image_subset
      _ = (hB.toFinset.card : ℕ∞) := by rw [← Set.encard_coe_eq_coe_finsetCard]; simp
  have hsum : All.encard ≤ Good.encard + Bad.encard := by
    rw [hAll_eq]; exact Set.encard_union_le Good Bad
  have hle_sum : ((N : ℕ∞) + (hB.toFinset.card : ℕ∞)) ≤ Good.encard + (hB.toFinset.card : ℕ∞) := by
    calc (N : ℕ∞) + (hB.toFinset.card : ℕ∞) = ((N + hB.toFinset.card : ℕ) : ℕ∞) := by push_cast; rfl
      _ ≤ All.encard := hcard
      _ ≤ Good.encard + Bad.encard := hsum
      _ ≤ Good.encard + (hB.toFinset.card : ℕ∞) := add_le_add le_rfl hBad_le
  exact (ENat.add_le_add_iff_right (WithTop.coe_ne_top)).mp hle_sum

/-! ## 4. Genus-`g` branched double cover `Σ_g → T²` (`g ≥ 2`) -/

/-- `branchPoly g t x` is `2π`-periodic in `t` and `x`. -/
lemma branchPoly_add_int (g : ℕ) (t x : ℝ) (k₁ k₂ : ℤ) :
    branchPoly g (t + (k₁ : ℝ) * (2 * Real.pi)) (x + (k₂ : ℝ) * (2 * Real.pi)) = branchPoly g t x := by
  unfold branchPoly
  have hc1 : Real.cos (t + (k₁ : ℝ) * (2 * Real.pi)) = Real.cos t :=
    Real.cos_add_int_mul_two_pi t k₁
  have hc2 : Real.cos (x + (k₂ : ℝ) * (2 * Real.pi)) = Real.cos x :=
    Real.cos_add_int_mul_two_pi x k₂
  have hs2 : Real.sin (x + (k₂ : ℝ) * (2 * Real.pi)) = Real.sin x :=
    Real.sin_add_int_mul_two_pi x k₂
  simp only [hc1, hc2, hs2]

/-- Explicit real/imaginary decomposition of `branchPoly g t x`. -/
lemma branchPoly_eq (g : ℕ) (t x : ℝ) :
    branchPoly g t x = ((2 - Real.cos t - Real.cos x - 1 / 2 : ℝ) : ℂ) +
      Complex.I * ((∏ k : Fin (g - 1), (Real.sin x - Real.sin (branchAngle g k)) : ℝ) : ℂ) := by
  unfold branchPoly
  simp [Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_sub, Complex.ofReal_prod]

/-- The set of branch values of `branchPoly g` on `T²` is finite (at most `4(g - 1)` points). -/
lemma branchValues_finite {T2 : RealAnalyticSurface} (eT : T2.carrier ≃ₜ Torus2Carrier) (g : ℕ) :
    {p : T2.carrier | ∃ t x : ℝ,
      eT p = ((t : AddCircle (2 * Real.pi)), (x : AddCircle (2 * Real.pi))) ∧
      branchPoly g t x = 0}.Finite := by
  -- For any `s : ℝ`, `{u : AddCircle (2π) | ∃ x, ↑x = u ∧ sin x = s}` is finite (≤ 2 elements),
  -- and `{u : AddCircle (2π) | ∃ t, ↑t = u ∧ cos t = s}` is finite (≤ 2 elements):
  have hsin_fin : ∀ s : ℝ, {u : AddCircle (2 * Real.pi) | ∃ x : ℝ, (x : AddCircle (2 * Real.pi)) = u ∧ Real.sin x = s}.Finite := by
    intro s
    refine (Set.Finite.insert ((Real.arcsin s : ℝ) : AddCircle (2 * Real.pi))
      (Set.finite_singleton (((Real.pi - Real.arcsin s : ℝ) : AddCircle (2 * Real.pi))))).subset ?_
    rintro u ⟨x, rfl, hxs⟩
    have hmem : Real.sin (Real.arcsin s) = Real.sin x := by
      rw [hxs, Real.sin_arcsin (hxs ▸ Real.neg_one_le_sin x) (hxs ▸ Real.sin_le_one x)]
    obtain ⟨k, hk | hk⟩ := Real.sin_eq_sin_iff.mp hmem.symm
    · left; exact (modTwoPi_eq_iff_addCircle _ _).mpr ⟨-k, by push_cast; linarith⟩
    · right; exact (modTwoPi_eq_iff_addCircle _ _).mpr ⟨k, by push_cast; linarith⟩
  have hcos_fin : ∀ c : ℝ, {u : AddCircle (2 * Real.pi) | ∃ t : ℝ, (t : AddCircle (2 * Real.pi)) = u ∧ Real.cos t = c}.Finite := by
    intro c
    refine (Set.Finite.insert ((Real.arccos c : ℝ) : AddCircle (2 * Real.pi))
      (Set.finite_singleton (((-Real.arccos c : ℝ) : AddCircle (2 * Real.pi))))).subset ?_
    rintro u ⟨t, rfl, htc⟩
    have hmem : Real.cos (Real.arccos c) = Real.cos t := by
      rw [htc, Real.cos_arccos (htc ▸ Real.neg_one_le_cos t) (htc ▸ Real.cos_le_one t)]
    obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.mp hmem.symm
    · left; exact (modTwoPi_eq_iff_addCircle _ _).mpr ⟨-k, by push_cast; linarith⟩
    · right; exact (modTwoPi_eq_iff_addCircle _ _).mpr ⟨k, by push_cast; linarith⟩
  -- Build an explicit finite superset in `Torus2Carrier`:
  let Xs : Set (AddCircle (2 * Real.pi)) :=
    ⋃ k : Fin (g - 1), {u | ∃ x : ℝ, (x : AddCircle (2 * Real.pi)) = u ∧ Real.sin x = Real.sin (branchAngle g k)}
  have hXs_fin : Xs.Finite := Set.finite_iUnion (fun k => hsin_fin _)
  let Pairs : Set Torus2Carrier :=
    ⋃ u ∈ Xs, {v : AddCircle (2 * Real.pi) | ∃ t x : ℝ, (t : AddCircle (2 * Real.pi)) = v ∧
      (x : AddCircle (2 * Real.pi)) = u ∧ Real.cos t = 3 / 2 - Real.cos x} ×ˢ {u}
  have hPairs_fin : Pairs.Finite := by
    refine hXs_fin.biUnion fun u _ => ?_
    obtain ⟨x₀, hx₀⟩ := QuotientAddGroup.mk_surjective u
    have hsub : {v : AddCircle (2 * Real.pi) | ∃ t x : ℝ, (t : AddCircle (2 * Real.pi)) = v ∧
        (x : AddCircle (2 * Real.pi)) = u ∧ Real.cos t = 3 / 2 - Real.cos x} ⊆
        {v | ∃ t : ℝ, (t : AddCircle (2 * Real.pi)) = v ∧ Real.cos t = 3 / 2 - Real.cos x₀} := by
      rintro v ⟨t, x, rfl, hxu, hcos⟩
      obtain ⟨k, hk⟩ := (modTwoPi_eq_iff_addCircle x x₀).mp (hxu.trans hx₀.symm)
      rw [hk, Real.cos_add_int_mul_two_pi] at hcos
      exact ⟨t, rfl, hcos⟩
    exact ((hcos_fin (3 / 2 - Real.cos x₀)).subset hsub).prod (Set.finite_singleton u)
  refine (hPairs_fin.preimage eT.injective.injOn).subset ?_
  rintro p ⟨t, x, hp, hzero⟩
  rw [mem_preimage, hp]
  have hre : 2 - Real.cos t - Real.cos x - 1 / 2 = 0 := by
    have := congrArg Complex.re hzero
    unfold branchPoly at this
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, one_mul, sub_zero, add_zero, Complex.zero_re] at this
    exact this
  have him : ∏ k : Fin (g - 1), (Real.sin x - Real.sin (branchAngle g k)) = 0 := by
    have := congrArg Complex.im hzero
    unfold branchPoly at this
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, add_zero, zero_add, Complex.zero_im] at this
    exact this
  obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.mp him
  have hx_mem : ((x : AddCircle (2 * Real.pi))) ∈ Xs :=
    Set.mem_iUnion.mpr ⟨k, ⟨x, rfl, sub_eq_zero.mp hk⟩⟩
  exact Set.mem_iUnion₂.mpr ⟨(x : AddCircle (2 * Real.pi)), hx_mem, ⟨⟨t, x, rfl, rfl, by linarith⟩, rfl⟩⟩

/-- Real 2D representation of `branchPoly g (z 0) (z 1)`. -/
noncomputable def branchPolyR (g : ℕ) (z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![(branchPoly g (z 0) (z 1)).re, (branchPoly g (z 0) (z 1)).im]

lemma branchPolyR_analyticOn (g : ℕ) : AnalyticOnNhd ℝ (branchPolyR g) Set.univ := by
  intro z _
  have hz0 : AnalyticAt ℝ (fun p : Fin 2 → ℝ => p 0) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).analyticAt z
  have hz1 : AnalyticAt ℝ (fun p : Fin 2 → ℝ => p 1) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).analyticAt z
  have hre : AnalyticAt ℝ (fun p : Fin 2 → ℝ => (branchPoly g (p 0) (p 1)).re) z := by
    have heq : (fun p : Fin 2 → ℝ => (branchPoly g (p 0) (p 1)).re) =
        fun p => 2 - Real.cos (p 0) - Real.cos (p 1) - 1 / 2 := by
      funext p; unfold branchPoly
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, zero_mul, one_mul, sub_zero, add_zero]
    rw [heq]
    exact (((analyticAt_const.sub (Real.analyticAt_cos.comp hz0)).sub
      (Real.analyticAt_cos.comp hz1)).sub analyticAt_const)
  have him : AnalyticAt ℝ (fun p : Fin 2 → ℝ => (branchPoly g (p 0) (p 1)).im) z := by
    have heq : (fun p : Fin 2 → ℝ => (branchPoly g (p 0) (p 1)).im) =
        fun p => ∏ k : Fin (g - 1), (Real.sin (p 1) - Real.sin (branchAngle g k)) := by
      funext p; unfold branchPoly
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, zero_mul, one_mul, add_zero, zero_add]
    rw [heq]
    exact Finset.analyticAt_fun_prod Finset.univ fun k _ =>
      (Real.analyticAt_sin.comp hz1).sub analyticAt_const
  exact analyticAt_fin2 hre him

/-- Real differential of `z ↦ z^2` on `ℂ ≃ ℝ²`: multiplication by `2 w`. -/
def sqDeriv2 (w : ℂ) (v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![2 * w.re * v 0 - 2 * w.im * v 1, 2 * w.im * v 0 + 2 * w.re * v 1]

/-- Multiplication by `½ w̄` on `ℂ ≃ ℝ²`. -/
noncomputable def mulConjHalf2 (w : ℂ) (v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![(w.re * v 0 + w.im * v 1) / 2, (-w.im * v 0 + w.re * v 1) / 2]

lemma sqDeriv2_mulConjHalf2 (w : ℂ) (v : Fin 2 → ℝ) :
    sqDeriv2 w (mulConjHalf2 w v) = (Complex.normSq w) • v := by
  ext i; fin_cases i <;> simp [sqDeriv2, mulConjHalf2, Complex.normSq_apply] <;> ring

lemma sqDeriv2_injective {w : ℂ} (hw : w ≠ 0) : Function.Injective (sqDeriv2 w) := by
  intro u v huv
  have h0 := congrFun huv 0
  have h1 := congrFun huv 1
  simp only [sqDeriv2, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hns : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw
  rw [Complex.normSq_apply] at hns
  have hmul0 : 2 * (w.re * w.re + w.im * w.im) * (u 0 - v 0) = 0 := by
    linear_combination w.re * h0 + w.im * h1
  have hmul1 : 2 * (w.re * w.re + w.im * w.im) * (u 1 - v 1) = 0 := by
    linear_combination -w.im * h0 + w.re * h1
  ext i; fin_cases i <;> dsimp
  · nlinarith [hmul0, hns]
  · nlinarith [hmul1, hns]

set_option maxHeartbeats 1600000 in
/-- **Higher-genus branched double cover (`Σ_g`, `g ≥ 2`) counterexample:**
Lifting any torus family with unbounded hyperbolic periodic orbits to `Σ_g` yields a
jointly real analytic family over `T²` with unbounded numbers of hyperbolic periodic orbits. -/
theorem branchedCover_unbounded_hyperbolic
    (T2 : RealAnalyticSurface) (g : ℕ) (S : RealAnalyticSurface)
    (hSigma : IsStandardBranchedCover T2 g S)
    (F : AnalyticVectorFieldFamily T2.toRealAnalyticManifold T2)
    (hF_unb : ∀ N : ℕ, ∃ p : T2.carrier,
      (N : ℕ∞) ≤ {O : Set T2.carrier | IsHyperbolicPeriodicOrbit (F.eval p) O}.encard) :
    ∃ FS : AnalyticVectorFieldFamily T2.toRealAnalyticManifold S,
      ∀ N : ℕ, ∃ p : T2.carrier,
        (N : ℕ∞) ≤ {O : Set S.carrier | IsHyperbolicPeriodicOrbit (FS.eval p) O}.encard := by
  obtain ⟨hg, _, eT, eS, heT, hw_an, hcharts⟩ := hSigma
  let π : S.carrier → T2.carrier := fun q => eT.symm (eS q).1.1
  have hπ_cont : Continuous π := eT.symm.continuous.comp (continuous_fst.comp (continuous_subtype_val.comp eS.continuous))
  let wFun : S.carrier → ℂ := fun q => (eS q).1.2
  have hw_cont : Continuous wFun := continuous_snd.comp (continuous_subtype_val.comp eS.continuous)
  let wChart : S.idx → (Fin 2 → ℝ) → ℂ := fun i u => wFun (S.invFun i u)
  let wChartR : S.idx → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun i u => ![(wChart i u).re, (wChart i u).im]
  have hwChartR_an : ∀ i, AnalyticOnNhd ℝ (wChartR i) (S.target i) := fun i u hu => by
    have h1 := hw_an i u hu
    exact analyticAt_fin2 ((Complex.reCLM.analyticAt _).comp h1) ((Complex.imCLM.analyticAt _).comp h1)
  -- Helper: `π` in charts `i` (of `S`) and `j` (of `T2`) satisfies `(wChart i v)^2 = branchPoly g (φ v 0) (φ v 1)`:
  have hw_sq_eq : ∀ (i : S.idx) (j : T2.idx) (v : Fin 2 → ℝ),
      v ∈ S.target i → π (S.invFun i v) ∈ T2.dom j →
      (wChart i v) ^ 2 = branchPoly g (T2.toFun j (π (S.invFun i v)) 0) (T2.toFun j (π (S.invFun i v)) 1) := by
    intro i j v hv hdom
    obtain ⟨t, x, htx, hsq⟩ := (eS (S.invFun i v)).2
    have heq_t2 : ((T2.toFun j (π (S.invFun i v)) 0 : AddCircle (2 * Real.pi)),
        (T2.toFun j (π (S.invFun i v)) 1 : AddCircle (2 * Real.pi))) =
        ((t : AddCircle (2 * Real.pi)), (x : AddCircle (2 * Real.pi))) := by
      rw [← heT j _ (T2.mapsTo_toFun j hdom), T2.left_inv j hdom]
      dsimp only [π]; rw [eT.apply_symm_apply, htx]
    obtain ⟨k₁, hk₁⟩ := (modTwoPi_eq_iff_addCircle _ _).mp (congrArg Prod.fst heq_t2)
    obtain ⟨k₂, hk₂⟩ := (modTwoPi_eq_iff_addCircle _ _).mp (congrArg Prod.snd heq_t2)
    rw [hk₁, hk₂, branchPoly_add_int]
    exact hsq
  -- Differentiate `(wChart i v)^2 = branchPoly g (φ v)` at any `v`:
  have hchain_sq : ∀ (i : S.idx) (j : T2.idx) (v : Fin 2 → ℝ),
      v ∈ S.target i → π (S.invFun i v) ∈ T2.dom j →
      AnalyticAt ℝ (fun y => T2.toFun j (π (S.invFun i y))) v →
      ∀ ξ : Fin 2 → ℝ,
        sqDeriv2 (wChart i v) (fderiv ℝ (wChartR i) v ξ) =
          fderiv ℝ (branchPolyR g) (T2.toFun j (π (S.invFun i v)))
            (fderiv ℝ (fun y => T2.toFun j (π (S.invFun i y))) v ξ) := by
    intro i j v hv hdom hφ_an ξ
    let φ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y => T2.toFun j (π (S.invFun i y))
    let sqR : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun z => ![z 0 ^ 2 - z 1 ^ 2, 2 * z 0 * z 1]
    have hev : (fun y => sqR (wChartR i y)) =ᶠ[𝓝 v] fun y => branchPolyR g (φ y) := by
      have hopen : IsOpen (S.target i ∩ (fun y => π (S.invFun i y)) ⁻¹' T2.dom j) :=
        (hπ_cont.comp_continuousOn (S.invFun_cont i)).isOpen_inter_preimage (S.target_open i) (T2.dom_open j)
      filter_upwards [hopen.mem_nhds ⟨hv, hdom⟩] with y hy
      have hsq := hw_sq_eq i j y hy.1 hy.2
      ext idx; fin_cases idx
      · have hre := congrArg Complex.re hsq
        dsimp [sqR, wChartR, branchPolyR, φ]
        simp only [sq, Complex.mul_re] at hre
        linarith
      · have him := congrArg Complex.im hsq
        dsimp [sqR, wChartR, branchPolyR, φ]
        simp only [sq, Complex.mul_im] at him
        linarith
    -- Compute `fderiv ℝ sqR (wChartR i v) = sqDeriv2 (wChart i v)`:
    let Lsq : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
      { toFun := sqDeriv2 (wChart i v)
        map_add' := fun a b => by ext idx; fin_cases idx <;> simp [sqDeriv2] <;> ring
        map_smul' := fun r a => by ext idx; fin_cases idx <;> simp [sqDeriv2] <;> ring
        cont := by
          rw [continuous_pi_iff]; intro idx; fin_cases idx
          · exact (continuous_const.mul (continuous_apply 0)).sub (continuous_const.mul (continuous_apply 1))
          · exact (continuous_const.mul (continuous_apply 0)).add (continuous_const.mul (continuous_apply 1)) }
    have hdsq : HasFDerivAt sqR Lsq (wChartR i v) := by
      have p0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).hasFDerivAt (x := wChartR i v)
      have p1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).hasFDerivAt (x := wChartR i v)
      have h0 : HasFDerivAt (fun z : Fin 2 → ℝ => z 0 ^ 2 - z 1 ^ 2)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).comp Lsq) (wChartR i v) := by
        refine ((p0.pow 2).sub (p1.pow 2)).congr_fderiv ?_
        ext a; simp [wChartR, Lsq, sqDeriv2]
      have h1 : HasFDerivAt (fun z : Fin 2 → ℝ => 2 * z 0 * z 1)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).comp Lsq) (wChartR i v) := by
        refine ((p0.const_mul 2).mul p1).congr_fderiv ?_
        ext a; simp [wChartR, Lsq, sqDeriv2]; ring
      have hpi : HasFDerivAt (fun z idx => sqR z idx)
          (ContinuousLinearMap.pi fun idx => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) idx).comp Lsq)
          (wChartR i v) :=
        hasFDerivAt_pi.mpr fun idx => by
          fin_cases idx
          · exact h0
          · exact h1
      exact hpi.congr_fderiv (by ext a idx; simp)
    have hdL := hdsq.comp v (hwChartR_an i v hv).differentiableAt.hasFDerivAt
    have hdR := (branchPolyR_analyticOn g (φ v) (mem_univ _)).differentiableAt.hasFDerivAt.comp v
      hφ_an.differentiableAt.hasFDerivAt
    have heq_fderiv := (hdL.congr_of_eventuallyEq hev.symm).unique hdR
    exact congrFun (congrArg DFunLike.coe heq_fderiv) ξ
  -- Independence of the target chart `j` of `T2` for `Dφ` and `F.localVec`:
  have hchart_indep : ∀ (α : T2.idx) (i : S.idx) (j₁ j₂ : T2.idx) (a u : Fin 2 → ℝ),
      a ∈ T2.target α → u ∈ S.target i →
      π (S.invFun i u) ∈ T2.dom j₁ → π (S.invFun i u) ∈ T2.dom j₂ →
      AnalyticAt ℝ (fun y => T2.toFun j₁ (π (S.invFun i y))) u →
      AnalyticAt ℝ (fun y => T2.toFun j₂ (π (S.invFun i y))) u →
      fderiv ℝ (fun y => T2.toFun j₁ (π (S.invFun i y))) u =
        fderiv ℝ (fun y => T2.toFun j₂ (π (S.invFun i y))) u ∧
      F.localVec α j₁ (a, T2.toFun j₁ (π (S.invFun i u))) =
        F.localVec α j₂ (a, T2.toFun j₂ (π (S.invFun i u))) := by
    intro α i j₁ j₂ a u ha hu hd1 hd2 hφ1 hφ2
    have htrans_mem : T2.toFun j₁ (π (S.invFun i u)) ∈ T2.transDom j₁ j₂ :=
      ⟨T2.mapsTo_toFun j₁ hd1, by change T2.invFun j₁ (T2.toFun j₁ (π (S.invFun i u))) ∈ T2.dom j₂; rw [T2.left_inv j₁ hd1]; exact hd2⟩
    have hopen : IsOpen (S.target i ∩ (fun y => π (S.invFun i y)) ⁻¹' T2.dom j₁) :=
      (hπ_cont.comp_continuousOn (S.invFun_cont i)).isOpen_inter_preimage (S.target_open i) (T2.dom_open j₁)
    have hev : (fun y => T2.toFun j₂ (π (S.invFun i y))) =ᶠ[𝓝 u]
        (T2.trans j₁ j₂) ∘ (fun y => T2.toFun j₁ (π (S.invFun i y))) := by
      filter_upwards [hopen.mem_nhds ⟨hu, hd1⟩] with y hy
      change T2.toFun j₂ (π (S.invFun i y)) = T2.toFun j₂ (T2.invFun j₁ (T2.toFun j₁ (π (S.invFun i y))))
      rw [T2.left_inv j₁ hy.2]
    have hd_comp : HasFDerivAt (fun y => T2.toFun j₂ (π (S.invFun i y)))
        ((fderiv ℝ (T2.trans j₁ j₂) (T2.toFun j₁ (π (S.invFun i u)))).comp
          (fderiv ℝ (fun y => T2.toFun j₁ (π (S.invFun i y))) u)) u :=
      ((T2.trans_analytic j₁ j₂ _ htrans_mem).differentiableAt.hasFDerivAt.comp u
        hφ1.differentiableAt.hasFDerivAt).congr_of_eventuallyEq hev
    rw [standardTorus2_fderiv_trans heT j₁ j₂ htrans_mem, ContinuousLinearMap.id_comp] at hd_comp
    have hsc := F.surface_compat α j₁ j₂ a _ ha htrans_mem
    rw [standardTorus2_fderiv_trans heT j₁ j₂ htrans_mem, ContinuousLinearMap.id_apply] at hsc
    unfold RealAnalyticManifold.trans at hsc; rw [T2.left_inv j₁ hd1] at hsc
    exact ⟨hd_comp.fderiv.symm, hsc.symm⟩
  -- Define the lifted family `FS` on `Σ_g`:
  let localLift : T2.idx → S.idx → (Fin 2 → ℝ) × (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun α i p =>
    if h : p.2 ∈ S.target i ∧ wChart i p.2 ≠ 0 then
      let j := Classical.choose (hcharts i p.2 h.1)
      inv2 (fderiv ℝ (fun v => T2.toFun j (π (S.invFun i v))) p.2)
        (Complex.normSq (wChart i p.2) • F.localVec α j (p.1, T2.toFun j (π (S.invFun i p.2))))
    else 0
  -- Key agreement lemma: for ANY `j` with `π (S.invFun i v) ∈ T2.dom j`, `localLift` matches the formula with `j`:
  have hlift_eq_unbr : ∀ (α : T2.idx) (i : S.idx) (j : T2.idx) (a v : Fin 2 → ℝ),
      a ∈ T2.target α → v ∈ S.target i → wChart i v ≠ 0 →
      π (S.invFun i v) ∈ T2.dom j →
      AnalyticAt ℝ (fun y => T2.toFun j (π (S.invFun i y))) v →
      localLift α i (a, v) =
        inv2 (fderiv ℝ (fun y => T2.toFun j (π (S.invFun i y))) v)
          (Complex.normSq (wChart i v) • F.localVec α j (a, T2.toFun j (π (S.invFun i v)))) := by
    intro α i j a v ha hv hwne hdom hφ_an
    dsimp only [localLift]; rw [dif_pos ⟨hv, hwne⟩]
    have hspec := Classical.choose_spec (hcharts i v hv)
    obtain ⟨hd_eq, hF_eq⟩ := hchart_indep α i _ j a v ha hv hspec.1 hdom hspec.2.1 hφ_an
    rw [hd_eq, hF_eq]
  -- Key agreement lemma near branch points: whenever `det (Dw v) ≠ 0`, `localLift` equals the `Dw⁻¹` formula!
  have hlift_eq_br : ∀ (α : T2.idx) (i : S.idx) (j : T2.idx) (a v : Fin 2 → ℝ),
      a ∈ T2.target α → v ∈ S.target i → π (S.invFun i v) ∈ T2.dom j →
      AnalyticAt ℝ (fun y => T2.toFun j (π (S.invFun i y))) v →
      (fderiv ℝ (wChartR i) v).toLinearMap.det ≠ 0 →
      localLift α i (a, v) =
        inv2 (fderiv ℝ (wChartR i) v)
          (mulConjHalf2 (wChart i v)
            (fderiv ℝ (branchPolyR g) (T2.toFun j (π (S.invFun i v)))
              (F.localVec α j (a, T2.toFun j (π (S.invFun i v)))))) := by
    intro α i j a v ha hv hdom hφ_an hdet_w
    by_cases hw0 : wChart i v = 0
    · dsimp only [localLift]; rw [dif_neg (fun h => h.2 hw0)]
      have hmc : mulConjHalf2 (wChart i v)
          (fderiv ℝ (branchPolyR g) (T2.toFun j (π (S.invFun i v)))
            (F.localVec α j (a, T2.toFun j (π (S.invFun i v))))) = 0 := by
        rw [hw0]; ext idx; fin_cases idx <;> simp [mulConjHalf2]
      rw [hmc]; unfold inv2 adj2; ext idx; fin_cases idx <;> simp
    · rw [hlift_eq_unbr α i j a v ha hv hw0 hdom hφ_an]
      have hspec := Classical.choose_spec (hcharts i v hv)
      obtain ⟨hd_eq, _⟩ := hchart_indep α i _ j a v ha hv hspec.1 hdom hspec.2.1 hφ_an
      have hdet_φ : (fderiv ℝ (fun y => T2.toFun j (π (S.invFun i y))) v).toLinearMap.det ≠ 0 := by
        rw [← hd_eq]; exact hspec.2.2.1 hw0
      -- Show `fderiv (wChartR i) v` maps both sides to the same vector after applying `sqDeriv2 (wChart i v)`:
      set LHS := inv2 (fderiv ℝ (fun y => T2.toFun j (π (S.invFun i y))) v)
        (Complex.normSq (wChart i v) • F.localVec α j (a, T2.toFun j (π (S.invFun i v))))
      set RHS := inv2 (fderiv ℝ (wChartR i) v)
        (mulConjHalf2 (wChart i v)
          (fderiv ℝ (branchPolyR g) (T2.toFun j (π (S.invFun i v)))
            (F.localVec α j (a, T2.toFun j (π (S.invFun i v))))))
      have hsq_eq : sqDeriv2 (wChart i v) (fderiv ℝ (wChartR i) v LHS) =
          sqDeriv2 (wChart i v) (fderiv ℝ (wChartR i) v RHS) := by
        rw [hchain_sq i j v hv hdom hφ_an LHS, apply_inv2 hdet_φ, map_smul,
          apply_inv2 hdet_w, sqDeriv2_mulConjHalf2]
      have hDw_eq := sqDeriv2_injective hw0 hsq_eq
      calc LHS = inv2 (fderiv ℝ (wChartR i) v) (fderiv ℝ (wChartR i) v LHS) := (inv2_apply hdet_w LHS).symm
        _ = inv2 (fderiv ℝ (wChartR i) v) (fderiv ℝ (wChartR i) v RHS) := by rw [hDw_eq]
        _ = RHS := inv2_apply hdet_w RHS
  -- Build `FS : AnalyticVectorFieldFamily T2.toRealAnalyticManifold S`:
  let FS : AnalyticVectorFieldFamily T2.toRealAnalyticManifold S :=
    { localVec := localLift
      analytic := fun α i ⟨a, u⟩ ⟨ha, hu⟩ => by
        obtain ⟨j, hdom, hφ_an, hdet_ne, hdet_eq⟩ := hcharts i u hu
        have hopen_φ : IsOpen (S.target i ∩ (fun v => π (S.invFun i v)) ⁻¹' T2.dom j) :=
          (hπ_cont.comp_continuousOn (S.invFun_cont i)).isOpen_inter_preimage (S.target_open i) (T2.dom_open j)
        have hφ_ev_an : ∀ᶠ v in 𝓝 u, AnalyticAt ℝ (fun y => T2.toFun j (π (S.invFun i y))) v :=
          hφ_an.eventually_analyticAt
        by_cases hw0 : wChart i u = 0
        · -- Branch point: agree on a neighborhood with the analytic `Dw⁻¹` formula!
          have hdet_w0 : (fderiv ℝ (wChartR i) u).toLinearMap.det ≠ 0 := hdet_eq hw0
          have hdet_cont : ContinuousAt (fun v => detCLM2 (fderiv ℝ (wChartR i) v)) u :=
            (((hwChartR_an i u hu).fderiv.continuousAt).comp continuousAt_id |> fun _ => by
              have h1 := ((hwChartR_an i u hu).fderiv)
              have hent : ∀ (e : Fin 2 → ℝ) (idx : Fin 2), ContinuousAt (fun v => fderiv ℝ (wChartR i) v e idx) u := fun e idx =>
                (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) idx).comp
                  (ContinuousLinearMap.apply ℝ (Fin 2 → ℝ) e)).continuous.continuousAt).comp h1.continuousAt
              exact ((hent ![1, 0] 0).mul (hent ![0, 1] 1)).sub ((hent ![0, 1] 0).mul (hent ![1, 0] 1)))
          have hdet_ev : ∀ᶠ v in 𝓝 u, (fderiv ℝ (wChartR i) v).toLinearMap.det ≠ 0 := by
            have hne0 : detCLM2 (fderiv ℝ (wChartR i) u) ≠ 0 := by rw [detCLM2_eq_det]; exact hdet_w0
            filter_upwards [hdet_cont.eventually_ne hne0] with v hv
            rwa [← detCLM2_eq_det]
          let G : (Fin 2 → ℝ) × (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun p =>
            inv2 (fderiv ℝ (wChartR i) p.2)
              (mulConjHalf2 (wChart i p.2)
                (fderiv ℝ (branchPolyR g) (T2.toFun j (π (S.invFun i p.2)))
                  (F.localVec α j (p.1, T2.toFun j (π (S.invFun i p.2))))))
          have hG_an : AnalyticAt ℝ G (a, u) := by
            have hsnd : AnalyticAt ℝ (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => p.2) (a, u) :=
              (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)).analyticAt _
            have hfst : AnalyticAt ℝ (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => p.1) (a, u) :=
              (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)).analyticAt _
            have hφp : AnalyticAt ℝ (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => T2.toFun j (π (S.invFun i p.2))) (a, u) :=
              AnalyticAt.comp (g := fun v => T2.toFun j (π (S.invFun i v))) hφ_an hsnd
            have hFp : AnalyticAt ℝ (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
                F.localVec α j (p.1, T2.toFun j (π (S.invFun i p.2)))) (a, u) :=
              AnalyticAt.comp (g := F.localVec α j)
                (F.analytic α j (a, T2.toFun j (π (S.invFun i u))) ⟨ha, T2.mapsTo_toFun j hdom⟩)
                (hfst.prod hφp)
            have hDh : AnalyticAt ℝ (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
                fderiv ℝ (branchPolyR g) (T2.toFun j (π (S.invFun i p.2)))
                  (F.localVec α j (p.1, T2.toFun j (π (S.invFun i p.2))))) (a, u) := by
              have hclm : AnalyticAt ℝ (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
                  fderiv ℝ (branchPolyR g) (T2.toFun j (π (S.invFun i p.2)))) (a, u) :=
                AnalyticAt.comp (g := fderiv ℝ (branchPolyR g))
                  ((branchPolyR_analyticOn g (T2.toFun j (π (S.invFun i u))) (mem_univ _)).fderiv) hφp
              exact analyticAt_clm2_apply hclm hFp
            have hw_re : AnalyticAt ℝ (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => (wChart i p.2).re) (a, u) :=
              AnalyticAt.comp (g := fun v => (wChart i v).re)
                ((Complex.reCLM.analyticAt _).comp (hw_an i u hu)) hsnd
            have hw_im : AnalyticAt ℝ (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => (wChart i p.2).im) (a, u) :=
              AnalyticAt.comp (g := fun v => (wChart i v).im)
                ((Complex.imCLM.analyticAt _).comp (hw_an i u hu)) hsnd
            have hDh0 : AnalyticAt ℝ (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
                fderiv ℝ (branchPolyR g) (T2.toFun j (π (S.invFun i p.2)))
                  (F.localVec α j (p.1, T2.toFun j (π (S.invFun i p.2)))) 0) (a, u) :=
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).analyticAt _).comp hDh
            have hDh1 : AnalyticAt ℝ (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
                fderiv ℝ (branchPolyR g) (T2.toFun j (π (S.invFun i p.2)))
                  (F.localVec α j (p.1, T2.toFun j (π (S.invFun i p.2)))) 1) (a, u) :=
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).analyticAt _).comp hDh
            have hmc : AnalyticAt ℝ (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
                mulConjHalf2 (wChart i p.2)
                  (fderiv ℝ (branchPolyR g) (T2.toFun j (π (S.invFun i p.2)))
                    (F.localVec α j (p.1, T2.toFun j (π (S.invFun i p.2)))))) (a, u) :=
              analyticAt_fin2
                (((hw_re.mul hDh0).add (hw_im.mul hDh1)).div analyticAt_const (by norm_num))
                ((((hw_im.neg).mul hDh0).add (hw_re.mul hDh1)).div analyticAt_const (by norm_num))
            exact analyticAt_inv2_fderiv (hwChartR_an i u hu) hsnd hmc hdet_w0
          have hev_eq : localLift α i =ᶠ[𝓝 (a, u)] G := by
            have hnhds_a : T2.target α ∈ 𝓝 a := (T2.target_open α).mem_nhds ha
            have hnhds_u : {v | v ∈ S.target i ∧ π (S.invFun i v) ∈ T2.dom j ∧
                AnalyticAt ℝ (fun y => T2.toFun j (π (S.invFun i y))) v ∧
                (fderiv ℝ (wChartR i) v).toLinearMap.det ≠ 0} ∈ 𝓝 u := by
              filter_upwards [hopen_φ.mem_nhds ⟨hu, hdom⟩, hφ_ev_an, hdet_ev] with v hv hv3 hv4
              exact ⟨hv.1, hv.2, hv3, hv4⟩
            rw [nhds_prod_eq]
            filter_upwards [Filter.prod_mem_prod hnhds_a hnhds_u] with ⟨b, v⟩ ⟨hb, hv1, hv2, hv3, hv4⟩
            exact hlift_eq_br α i j b v hb hv1 hv2 hv3 hv4
          exact hG_an.congr hev_eq.symm
        · -- Unbranched point (`wChart i u ≠ 0`): agree on a neighborhood with the analytic `Dφ⁻¹` formula!
          have hdet_φ0 : (fderiv ℝ (fun y => T2.toFun j (π (S.invFun i y))) u).toLinearMap.det ≠ 0 := hdet_ne hw0
          have hw_ev : ∀ᶠ v in 𝓝 u, wChart i v ≠ 0 := (hw_an i u hu).continuousAt.eventually_ne hw0
          let G : (Fin 2 → ℝ) × (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun p =>
            inv2 (fderiv ℝ (fun y => T2.toFun j (π (S.invFun i y))) p.2)
              (Complex.normSq (wChart i p.2) • F.localVec α j (p.1, T2.toFun j (π (S.invFun i p.2))))
          have hG_an : AnalyticAt ℝ G (a, u) := by
            have hsnd : AnalyticAt ℝ (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => p.2) (a, u) :=
              (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)).analyticAt _
            have hfst : AnalyticAt ℝ (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => p.1) (a, u) :=
              (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)).analyticAt _
            have hφp : AnalyticAt ℝ (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => T2.toFun j (π (S.invFun i p.2))) (a, u) :=
              AnalyticAt.comp (g := fun v => T2.toFun j (π (S.invFun i v))) hφ_an hsnd
            have hFp : AnalyticAt ℝ (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
                F.localVec α j (p.1, T2.toFun j (π (S.invFun i p.2)))) (a, u) :=
              AnalyticAt.comp (g := F.localVec α j)
                (F.analytic α j (a, T2.toFun j (π (S.invFun i u))) ⟨ha, T2.mapsTo_toFun j hdom⟩)
                (hfst.prod hφp)
            have hw_re : AnalyticAt ℝ (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => (wChart i p.2).re) (a, u) :=
              AnalyticAt.comp (g := fun v => (wChart i v).re)
                ((Complex.reCLM.analyticAt _).comp (hw_an i u hu)) hsnd
            have hw_im : AnalyticAt ℝ (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => (wChart i p.2).im) (a, u) :=
              AnalyticAt.comp (g := fun v => (wChart i v).im)
                ((Complex.imCLM.analyticAt _).comp (hw_an i u hu)) hsnd
            have hns : AnalyticAt ℝ (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => Complex.normSq (wChart i p.2)) (a, u) := by
              have heq : (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => Complex.normSq (wChart i p.2)) =
                  fun p => (wChart i p.2).re * (wChart i p.2).re + (wChart i p.2).im * (wChart i p.2).im := by
                funext p; exact Complex.normSq_apply _
              rw [heq]; exact (hw_re.mul hw_re).add (hw_im.mul hw_im)
            exact analyticAt_inv2_fderiv hφ_an hsnd (hns.smul hFp) hdet_φ0
          have hev_eq : localLift α i =ᶠ[𝓝 (a, u)] G := by
            have hnhds_a : T2.target α ∈ 𝓝 a := (T2.target_open α).mem_nhds ha
            have hnhds_u : {v | v ∈ S.target i ∧ π (S.invFun i v) ∈ T2.dom j ∧
                AnalyticAt ℝ (fun y => T2.toFun j (π (S.invFun i y))) v ∧ wChart i v ≠ 0} ∈ 𝓝 u := by
              filter_upwards [hopen_φ.mem_nhds ⟨hu, hdom⟩, hφ_ev_an, hw_ev] with v hv hv3 hv4
              exact ⟨hv.1, hv.2, hv3, hv4⟩
            rw [nhds_prod_eq]
            filter_upwards [Filter.prod_mem_prod hnhds_a hnhds_u] with ⟨b, v⟩ ⟨hb, hv1, hv2, hv3, hv4⟩
            exact hlift_eq_unbr α i j b v hb hv1 hv4 hv2 hv3
          exact hG_an.congr hev_eq.symm
      param_compat := fun α β i a x ha hx => by
        by_cases hw0 : wChart i x = 0
        · dsimp only [localLift]; rw [dif_neg (fun h => h.2 hw0), dif_neg (fun h => h.2 hw0)]
        · dsimp only [localLift]; rw [dif_pos ⟨hx, hw0⟩, dif_pos ⟨hx, hw0⟩]
          have hspec := Classical.choose_spec (hcharts i x hx)
          rw [F.param_compat α β _ a _ ha (T2.mapsTo_toFun _ hspec.1)]
      surface_compat := fun α i₁ i₂ a x ha hx => by
        have hx1 : x ∈ S.target i₁ := hx.1
        have hx2 : S.trans i₁ i₂ x ∈ S.target i₂ := S.mapsTo_toFun i₂ hx.2
        have hw_eq : wChart i₂ (S.trans i₁ i₂ x) = wChart i₁ x := by
          dsimp only [wChart, RealAnalyticManifold.trans]; rw [S.left_inv i₂ hx.2]
        by_cases hw0 : wChart i₁ x = 0
        · dsimp only [localLift]
          rw [dif_neg (fun h => h.2 (hw_eq.trans hw0)), dif_neg (fun h => h.2 hw0), map_zero]
        · obtain ⟨j, hdom1, hφ1_an, hdet1, _⟩ := hcharts i₁ x hx1
          have hdom2 : π (S.invFun i₂ (S.trans i₁ i₂ x)) ∈ T2.dom j := by
            unfold RealAnalyticManifold.trans; rw [S.left_inv i₂ hx.2]; exact hdom1
          have hφ2_an : AnalyticAt ℝ (fun y => T2.toFun j (π (S.invFun i₂ y))) (S.trans i₁ i₂ x) := by
            have htrans_inv_mem : S.trans i₁ i₂ x ∈ S.transDom i₂ i₁ :=
              ⟨hx2, by change S.invFun i₂ (S.toFun i₂ (S.invFun i₁ x)) ∈ S.dom i₁; rw [S.left_inv i₂ hx.2]; exact S.mapsTo_invFun i₁ hx1⟩
            have hopen2 : IsOpen (S.transDom i₂ i₁) :=
              (S.invFun_cont i₂).isOpen_inter_preimage (S.target_open i₂) (S.dom_open i₁)
            have hev : (fun y => T2.toFun j (π (S.invFun i₂ y))) =ᶠ[𝓝 (S.trans i₁ i₂ x)]
                fun y => T2.toFun j (π (S.invFun i₁ (S.trans i₂ i₁ y))) := by
              filter_upwards [hopen2.mem_nhds htrans_inv_mem] with y hy
              unfold RealAnalyticManifold.trans; rw [S.left_inv i₁ hy.2]
            have hinv_x : S.trans i₂ i₁ (S.trans i₁ i₂ x) = x := by
              unfold RealAnalyticManifold.trans; rw [S.left_inv i₂ hx.2, S.right_inv i₁ hx1]
            have hφ1_at : AnalyticAt ℝ (fun y => T2.toFun j (π (S.invFun i₁ y))) (S.trans i₂ i₁ (S.trans i₁ i₂ x)) :=
              hinv_x.symm ▸ hφ1_an
            exact (AnalyticAt.comp (g := fun y => T2.toFun j (π (S.invFun i₁ y))) hφ1_at (S.trans_analytic i₂ i₁ _ htrans_inv_mem)).congr hev.symm
          rw [hlift_eq_unbr α i₂ j a (S.trans i₁ i₂ x) ha hx2 (hw_eq.symm ▸ hw0) hdom2 hφ2_an,
              hlift_eq_unbr α i₁ j a x ha hx1 hw0 hdom1 hφ1_an, hw_eq]
          have hopen1 : IsOpen (S.transDom i₁ i₂) :=
            (S.invFun_cont i₁).isOpen_inter_preimage (S.target_open i₁) (S.dom_open i₂)
          have hev_comp : (fun y => T2.toFun j (π (S.invFun i₁ y))) =ᶠ[𝓝 x]
              fun y => T2.toFun j (π (S.invFun i₂ (S.trans i₁ i₂ y))) := by
            filter_upwards [hopen1.mem_nhds hx] with y hy
            unfold RealAnalyticManifold.trans; rw [S.left_inv i₂ hy.2]
          have hd_chain : fderiv ℝ (fun y => T2.toFun j (π (S.invFun i₁ y))) x =
              (fderiv ℝ (fun y => T2.toFun j (π (S.invFun i₂ y))) (S.trans i₁ i₂ x)).comp
                (fderiv ℝ (S.trans i₁ i₂) x) :=
            ((hφ2_an.differentiableAt.hasFDerivAt.comp x
              (S.trans_analytic i₁ i₂ x hx).differentiableAt.hasFDerivAt).congr_of_eventuallyEq hev_comp).fderiv
          have hdet2 : (fderiv ℝ (fun y => T2.toFun j (π (S.invFun i₂ y))) (S.trans i₁ i₂ x)).toLinearMap.det ≠ 0 := by
            have hspec2 := Classical.choose_spec (hcharts i₂ (S.trans i₁ i₂ x) hx2)
            obtain ⟨hd_eq2, _⟩ := hchart_indep α i₂ _ j a (S.trans i₁ i₂ x) ha hx2 hspec2.1 hdom2 hspec2.2.1 hφ2_an
            rw [← hd_eq2]
            exact hspec2.2.2.1 (show wChart i₂ (S.trans i₁ i₂ x) ≠ 0 by rw [hw_eq]; exact hw0)
          have hpt_eq : T2.toFun j (π (S.invFun i₂ (S.trans i₁ i₂ x))) = T2.toFun j (π (S.invFun i₁ x)) := by
            unfold RealAnalyticManifold.trans; rw [S.left_inv i₂ hx.2]
          rw [hpt_eq]
          set Xv := Complex.normSq (wChart i₁ x) • F.localVec α j (a, T2.toFun j (π (S.invFun i₁ x)))
          have happly : fderiv ℝ (fun y => T2.toFun j (π (S.invFun i₂ y))) (S.trans i₁ i₂ x)
              (fderiv ℝ (S.trans i₁ i₂) x (inv2 (fderiv ℝ (fun y => T2.toFun j (π (S.invFun i₁ y))) x) Xv)) = Xv := by
            change ((fderiv ℝ (fun y => T2.toFun j (π (S.invFun i₂ y))) (S.trans i₁ i₂ x)).comp
              (fderiv ℝ (S.trans i₁ i₂) x)) (inv2 (fderiv ℝ (fun y => T2.toFun j (π (S.invFun i₁ y))) x) Xv) = Xv
            rw [← hd_chain, apply_inv2 (hdet1 hw0)]
          calc inv2 (fderiv ℝ (fun y => T2.toFun j (π (S.invFun i₂ y))) (S.trans i₁ i₂ x)) Xv
              = inv2 (fderiv ℝ (fun y => T2.toFun j (π (S.invFun i₂ y))) (S.trans i₁ i₂ x))
                  (fderiv ℝ (fun y => T2.toFun j (π (S.invFun i₂ y))) (S.trans i₁ i₂ x)
                    (fderiv ℝ (S.trans i₁ i₂) x (inv2 (fderiv ℝ (fun y => T2.toFun j (π (S.invFun i₁ y))) x) Xv))) := by
                rw [happly]
            _ = fderiv ℝ (S.trans i₁ i₂) x (inv2 (fderiv ℝ (fun y => T2.toFun j (π (S.invFun i₁ y))) x) Xv) :=
                inv2_apply hdet2 _ }
  -- Now prove unbounded hyperbolic periodic orbits for `FS`:
  refine ⟨FS, fun N => ?_⟩
  let B : Set T2.carrier := {q | ∃ t x : ℝ,
    eT q = ((t : AddCircle (2 * Real.pi)), (x : AddCircle (2 * Real.pi))) ∧ branchPoly g t x = 0}
  have hB_fin : B.Finite := branchValues_finite eT g
  obtain ⟨p, hp_card⟩ := hF_unb (N + hB_fin.toFinset.card)
  have hGood_card := encard_hyperbolic_disjoint_finite hB_fin N hp_card
  refine ⟨p, ?_⟩
  -- Define deck involution `ι` on `S`: `eS (ι q) = ((eS q).1.1, -(eS q).1.2)`:
  let ι : S.carrier → S.carrier := fun q =>
    eS.symm ⟨((eS q).1.1, -(eS q).1.2), by
      obtain ⟨t, x, htx, hsq⟩ := (eS q).2
      exact ⟨t, x, htx, by simpa using hsq⟩⟩
  have hι_cont : Continuous ι := by
    refine eS.symm.continuous.comp (Continuous.subtype_mk ?_ _)
    exact (continuous_fst.comp (continuous_subtype_val.comp eS.continuous)).prodMk
      ((continuous_snd.comp (continuous_subtype_val.comp eS.continuous)).neg)
  have hι_inv : ∀ q, ι (ι q) = q := fun q => by
    dsimp only [ι]; apply eS.injective; rw [eS.apply_symm_apply, eS.apply_symm_apply]; ext <;> simp
  have hπ_ι : ∀ q, π (ι q) = π q := fun q => by dsimp only [π, ι]; rw [eS.apply_symm_apply]
  -- On `S \ π⁻¹(B)`, `π` is a local homeomorphism and 2-sheeted covering map onto `T2 \ B`!
  -- Specifically, for any `q ∈ S` with `π q ∉ B`, `wFun q ≠ 0`, `ι q ≠ q`, and `π` maps `S` surjectively onto `T2`:
  have hw_ne_of_notB : ∀ q, π q ∉ B → wFun q ≠ 0 := by
    intro q hq hw0
    apply hq
    obtain ⟨t, x, htx, hsq⟩ := (eS q).2
    refine ⟨t, x, ?_, ?_⟩
    · dsimp only [π]; rw [eT.apply_symm_apply, htx]
    · dsimp only [wFun] at hw0; rw [hw0, zero_pow two_ne_zero] at hsq; exact hsq.symm
  have hπ_surj : Function.Surjective π := by
    intro y
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (eT y).1
    obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (eT y).2
    obtain ⟨w, hw⟩ := complex_exists_sq (branchPoly g t x)
    refine ⟨eS.symm ⟨(eT y, w), ⟨t, x, by rw [ht, hx, Prod.mk.eta], hw⟩⟩, ?_⟩
    dsimp only [π]; rw [eS.apply_symm_apply, eT.symm_apply_apply]
  have hπ_fib : ∀ q₁ q₂, π q₁ = π q₂ ↔ q₁ = q₂ ∨ q₁ = ι q₂ := by
    intro q₁ q₂
    constructor
    · intro h
      have h1 : (eS q₁).1.1 = (eS q₂).1.1 := eT.symm.injective h
      obtain ⟨t₁, x₁, htx1, hsq1⟩ := (eS q₁).2
      obtain ⟨t₂, x₂, htx2, hsq2⟩ := (eS q₂).2
      have htx : ((t₁ : AddCircle (2 * Real.pi)), (x₁ : AddCircle (2 * Real.pi))) =
          ((t₂ : AddCircle (2 * Real.pi)), (x₂ : AddCircle (2 * Real.pi))) :=
        htx1.symm.trans (h1.trans htx2)
      obtain ⟨k₁, hk₁⟩ := (modTwoPi_eq_iff_addCircle _ _).mp (congrArg Prod.fst htx)
      obtain ⟨k₂, hk₂⟩ := (modTwoPi_eq_iff_addCircle _ _).mp (congrArg Prod.snd htx)
      rw [hk₁, hk₂, branchPoly_add_int] at hsq1
      have hsq_eq : (eS q₁).1.2 ^ 2 = (eS q₂).1.2 ^ 2 := hsq1.trans hsq2.symm
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with heq | hneg
      · left; apply eS.injective; exact Subtype.ext (Prod.ext h1 heq)
      · right; apply eS.injective; dsimp only [ι]; rw [eS.apply_symm_apply]
        exact Subtype.ext (Prod.ext h1 hneg)
    · rintro (rfl | rfl)
      · rfl
      · exact hπ_ι q₂
  -- Helper: global `2π`-periodic Lipschitz bound for `branchNorm(q) = ‖branchPoly g (t, x)‖` along any integral curve of `F.eval p`:
  let XT := F.eval p
  let XS := FS.eval p
  have hXS_eq_unbr : ∀ (i : S.idx) (j : T2.idx) (v : Fin 2 → ℝ),
      v ∈ S.target i → wChart i v ≠ 0 → π (S.invFun i v) ∈ T2.dom j →
      AnalyticAt ℝ (fun y => T2.toFun j (π (S.invFun i y))) v →
      XS.localVec i v =
        inv2 (fderiv ℝ (fun y => T2.toFun j (π (S.invFun i y))) v)
          (Complex.normSq (wChart i v) • XT.localVec j (T2.toFun j (π (S.invFun i v)))) := by
    intro i j v hv hwne hdom hφ_an
    dsimp only [XS, XT, AnalyticVectorFieldFamily.eval, FS]
    set hcov : ∃ α : T2.idx, p ∈ T2.dom α := Set.mem_iUnion.mp (by rw [T2.cover]; exact mem_univ p)
    exact hlift_eq_unbr (Classical.choose hcov) i j (T2.toFun (Classical.choose hcov) p) v
      (T2.mapsTo_toFun _ (Classical.choose_spec hcov)) hv hwne hdom hφ_an
  -- Real analytic `branchPolyC : (Fin 2 → ℝ) → ℂ` and `branchNorm : T2.carrier → ℝ`:
  let branchPolyC : (Fin 2 → ℝ) → ℂ := fun u => branchPoly g (u 0) (u 1)
  have hbpC_diff : ContDiff ℝ 1 branchPolyC := by
    have han : AnalyticOnNhd ℝ branchPolyC Set.univ := fun z _ => by
      have hR := branchPolyR_analyticOn g z (mem_univ _)
      have h0 : AnalyticAt ℝ (fun u : Fin 2 → ℝ => (branchPoly g (u 0) (u 1)).re) z :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).analyticAt _).comp hR
      have h1 : AnalyticAt ℝ (fun u : Fin 2 → ℝ => (branchPoly g (u 0) (u 1)).im) z :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).analyticAt _).comp hR
      have heq : branchPolyC = fun u => Complex.ofRealCLM ((branchPoly g (u 0) (u 1)).re) +
          Complex.I * Complex.ofRealCLM ((branchPoly g (u 0) (u 1)).im) := by
        funext u; apply Complex.ext <;> simp [branchPolyC]
      rw [heq]
      exact ((Complex.ofRealCLM.analyticAt _).comp h0).add
        (analyticAt_const.mul ((Complex.ofRealCLM.analyticAt _).comp h1))
    exact contDiff_iff_contDiffAt.mpr fun z => (han z (mem_univ z)).contDiffAt.of_le le_top
  have hbpC_per : ∀ (u : Fin 2 → ℝ) (k₁ k₂ : ℤ),
      branchPolyC ![u 0 + (k₁ : ℝ) * (2 * Real.pi), u 1 + (k₂ : ℝ) * (2 * Real.pi)] = branchPolyC u :=
    fun u k₁ k₂ => branchPoly_add_int g (u 0) (u 1) k₁ k₂
  obtain ⟨L_bp, hL_bp_pos, hbp_lip⟩ :=
    torus_periodic_comp_integralCurve_lipschitz heT branchPolyC hbpC_diff hbpC_per XT
  let branchNorm : T2.carrier → ℝ := fun y =>
    ‖branchPolyC ![addCircleLift (eT y).1, addCircleLift (eT y).2]‖
  have hbranchNorm_eq : ∀ q : S.carrier, branchNorm (π q) = Complex.normSq (wFun q) := by
    intro q
    obtain ⟨t, x, htx, hsq⟩ := (eS q).2
    have h1 : ((addCircleLift (eT (π q)).1 : AddCircle (2 * Real.pi)),
        (addCircleLift (eT (π q)).2 : AddCircle (2 * Real.pi))) =
        ((t : AddCircle (2 * Real.pi)), (x : AddCircle (2 * Real.pi))) := by
      dsimp only [π]; rw [eT.apply_symm_apply, htx]
      ext <;> simp [addCircleLift_mk]
    obtain ⟨k₁, hk₁⟩ := (modTwoPi_eq_iff_addCircle _ _).mp (congrArg Prod.fst h1)
    obtain ⟨k₂, hk₂⟩ := (modTwoPi_eq_iff_addCircle _ _).mp (congrArg Prod.snd h1)
    have hval : branchPolyC ![addCircleLift (eT (π q)).1, addCircleLift (eT (π q)).2] = (wFun q) ^ 2 := by
      simp only [branchPolyC, wFun, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hk₁, hk₂, branchPoly_add_int, ← hsq]
    dsimp only [branchNorm]; rw [hval, norm_pow, Complex.normSq_eq_norm_sq]
  have hbranchNorm_pos_iff : ∀ y : T2.carrier, 0 < branchNorm y ↔ y ∉ B := by
    intro y
    obtain ⟨q, rfl⟩ := hπ_surj y
    rw [hbranchNorm_eq q, Complex.normSq_pos]
    constructor
    · intro hw hB
      obtain ⟨t, x, htx, hz⟩ := hB
      obtain ⟨t', x', htx', hsq'⟩ := (eS q).2
      have h1 : ((t' : AddCircle (2 * Real.pi)), (x' : AddCircle (2 * Real.pi))) =
          ((t : AddCircle (2 * Real.pi)), (x : AddCircle (2 * Real.pi))) := by
        dsimp only [π] at htx; rw [eT.apply_symm_apply] at htx; exact htx'.symm.trans htx
      obtain ⟨k₁, hk₁⟩ := (modTwoPi_eq_iff_addCircle _ _).mp (congrArg Prod.fst h1)
      obtain ⟨k₂, hk₂⟩ := (modTwoPi_eq_iff_addCircle _ _).mp (congrArg Prod.snd h1)
      rw [hk₁, hk₂, branchPoly_add_int, hz] at hsq'
      exact hw (sq_eq_zero_iff.mp hsq')
    · exact hw_ne_of_notB q
  have hbranchNorm_cont : Continuous branchNorm := by
    rw [continuous_iff_continuousAt]; intro y
    obtain ⟨q, rfl⟩ := hπ_surj y
    -- Show `branchNorm` is continuous at `π q` directly via charts of `T2`:
    obtain ⟨j, hj⟩ : ∃ j : T2.idx, π q ∈ T2.dom j := Set.mem_iUnion.mp (by rw [T2.cover]; exact mem_univ _)
    have hev : branchNorm =ᶠ[𝓝 (π q)] fun r => ‖branchPolyC (T2.toFun j r)‖ := by
      filter_upwards [(T2.dom_open j).mem_nhds hj] with r hr
      have h1' : ((T2.toFun j r 0 : AddCircle (2 * Real.pi)), (T2.toFun j r 1 : AddCircle (2 * Real.pi))) =
          ((addCircleLift (eT r).1 : AddCircle (2 * Real.pi)), (addCircleLift (eT r).2 : AddCircle (2 * Real.pi))) := by
        rw [← heT j _ (T2.mapsTo_toFun j hr), T2.left_inv j hr]; ext <;> simp [addCircleLift_mk]
      obtain ⟨k₁, hk₁⟩ := (modTwoPi_eq_iff_addCircle _ _).mp (congrArg Prod.fst h1')
      obtain ⟨k₂, hk₂⟩ := (modTwoPi_eq_iff_addCircle _ _).mp (congrArg Prod.snd h1')
      simp only [branchNorm, branchPolyC, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hk₁, hk₂, branchPoly_add_int]
    have hc : ContinuousAt (fun r => ‖branchPolyC (T2.toFun j r)‖) (π q) :=
      ((hbpC_diff.continuous.norm).continuousAt).comp ((T2.toFun_cont j).continuousAt ((T2.dom_open j).mem_nhds hj))
    exact hc.congr hev.symm
  have hbranchNorm_bdd : ∃ M > 0, ∀ y : T2.carrier, branchNorm y ≤ M := by
    have hne : (Set.univ : Set T2.carrier).Nonempty := ⟨eT.symm (0, 0), mem_univ _⟩
    obtain ⟨ymax, _, hymax⟩ := isCompact_univ.exists_isMaxOn hne hbranchNorm_cont.continuousOn
    exact ⟨branchNorm ymax + 1, by positivity, fun y => by
      have hle : branchNorm y ≤ branchNorm ymax := hymax (mem_univ y)
      linarith⟩
  obtain ⟨M_bp, hM_bp_pos, hM_bp⟩ := hbranchNorm_bdd
  -- Local analytic section of `π` around any unbranched point `q₀` (`π q₀ ∉ B`), via `ContDiffAt.to_localInverse`:
  have hlocal_sec : ∀ q₀ : S.carrier, π q₀ ∉ B →
      ∃ (W : Set S.carrier) (sec : T2.carrier → S.carrier) (i₀ : S.idx) (j₀ : T2.idx),
        IsOpen W ∧ q₀ ∈ W ∧ W ⊆ S.dom i₀ ∧ Disjoint W (ι '' W) ∧
        IsOpen (π '' W) ∧ π '' W ⊆ T2.dom j₀ ∧ π '' W ⊆ Bᶜ ∧
        ContinuousOn sec (π '' W) ∧
        (∀ y ∈ π '' W, sec y ∈ W ∧ π (sec y) = y) ∧
        (∀ q ∈ W, sec (π q) = q) ∧
        AnalyticAt ℝ (fun v => S.toFun i₀ (sec (T2.invFun j₀ v))) (T2.toFun j₀ (π q₀)) := by
    intro q₀ hq₀
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : S.idx, q₀ ∈ S.dom i₀ := Set.mem_iUnion.mp (by rw [S.cover]; exact mem_univ q₀)
    set u₀ := S.toFun i₀ q₀
    have hu₀ : u₀ ∈ S.target i₀ := S.mapsTo_toFun i₀ hi₀
    obtain ⟨j₀, hdom₀, hφ₀_an, hdet₀, _⟩ := hcharts i₀ u₀ hu₀
    have hπq₀_dom : π q₀ ∈ T2.dom j₀ := by dsimp only [u₀] at hdom₀; rwa [S.left_inv i₀ hi₀] at hdom₀
    have hw₀_ne : wChart i₀ u₀ ≠ 0 := by
      dsimp only [wChart, u₀]; rw [S.left_inv i₀ hi₀]; exact hw_ne_of_notB q₀ hq₀
    let φ₀ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun v => T2.toFun j₀ (π (S.invFun i₀ v))
    have hDφ₀ : (fderiv ℝ φ₀ u₀).toLinearMap.det ≠ 0 := hdet₀ hw₀_ne
    let L₀ : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ) := cle2OfDetNeZero (fderiv ℝ φ₀ u₀) hDφ₀
    have hcd₀ : ContDiffAt ℝ ⊤ φ₀ u₀ := hφ₀_an.contDiffAt
    have hf'₀ : HasFDerivAt φ₀ (L₀ : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) u₀ :=
      hφ₀_an.differentiableAt.hasFDerivAt
    have hn0 : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
    let eLoc := hcd₀.toOpenPartialHomeomorph φ₀ hf'₀ hn0
    have hinv_an : AnalyticAt ℝ eLoc.symm (φ₀ u₀) :=
      (hcd₀.to_localInverse hf'₀ hn0).analyticAt
    have hq₀_ne_ι : q₀ ≠ ι q₀ := by
      intro heq
      have h1 := congrArg wFun heq
      dsimp only [wFun, ι] at h1; rw [eS.apply_symm_apply] at h1
      have hre : (wFun q₀).re = -(wFun q₀).re := congrArg Complex.re h1
      have him : (wFun q₀).im = -(wFun q₀).im := congrArg Complex.im h1
      exact hw_ne_of_notB q₀ hq₀ (Complex.ext (by simp; linarith) (by simp; linarith))
    obtain ⟨V₁, V₂, hV1_open, hV2_open, hqV1, hιqV2, hV_disj⟩ := t2_separation hq₀_ne_ι
    let W₀ : Set S.carrier := V₁ ∩ ι ⁻¹' V₂ ∩ S.dom i₀ ∩ π ⁻¹' (T2.dom j₀ ∩ Bᶜ)
    have hB_open_compl : IsOpen Bᶜ := hB_fin.isClosed.isOpen_compl
    have hW₀_open : IsOpen W₀ :=
      ((hV1_open.inter (hV2_open.preimage hι_cont)).inter (S.dom_open i₀)).inter
        ((T2.dom_open j₀).inter hB_open_compl |>.preimage hπ_cont)
    have hq₀_W₀ : q₀ ∈ W₀ := ⟨⟨⟨hqV1, hιqV2⟩, hi₀⟩, ⟨hπq₀_dom, hq₀⟩⟩
    let U : Set (Fin 2 → ℝ) := eLoc.source ∩ (S.target i₀ ∩ S.invFun i₀ ⁻¹' W₀)
    have hU_open : IsOpen U :=
      eLoc.open_source.inter ((S.invFun_cont i₀).isOpen_inter_preimage (S.target_open i₀) hW₀_open)
    have hu₀_U : u₀ ∈ U := ⟨hcd₀.mem_toOpenPartialHomeomorph_source hf'₀ hn0, ⟨hu₀, by
      change S.invFun i₀ u₀ ∈ W₀; dsimp only [u₀]; rw [S.left_inv i₀ hi₀]; exact hq₀_W₀⟩⟩
    let W : Set S.carrier := S.invFun i₀ '' U
    have hW_eq : W = S.dom i₀ ∩ S.toFun i₀ ⁻¹' U := by
      ext q; constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨S.mapsTo_invFun i₀ hu.2.1, by change S.toFun i₀ (S.invFun i₀ u) ∈ U; rw [S.right_inv i₀ hu.2.1]; exact hu⟩
      · rintro ⟨hq, hqu⟩
        exact ⟨S.toFun i₀ q, hqu, S.left_inv i₀ hq⟩
    have hW_open : IsOpen W := by
      rw [hW_eq]; exact (S.toFun_cont i₀).isOpen_inter_preimage (S.dom_open i₀) hU_open
    have hq₀_W : q₀ ∈ W := ⟨u₀, hu₀_U, S.left_inv i₀ hi₀⟩
    have hW_sub_W₀ : W ⊆ W₀ := by rintro _ ⟨u, hu, rfl⟩; exact hu.2.2
    have hW_disj : Disjoint W (ι '' W) := by
      rw [Set.disjoint_left]
      rintro q hq ⟨r, hr, rfl⟩
      exact Set.disjoint_left.mp hV_disj (hW_sub_W₀ hq).1.1.1 (hW_sub_W₀ hr).1.1.2
    -- `π '' W = T2.invFun j₀ '' (eLoc '' U)`:
    have hV_open : IsOpen (eLoc '' U) := eLoc.isOpen_image_of_subset_source hU_open (fun _ h => h.1)
    have hπW_eq : π '' W = T2.dom j₀ ∩ T2.toFun j₀ ⁻¹' (eLoc '' U) := by
      ext y; constructor
      · rintro ⟨q, ⟨u, hu, rfl⟩, rfl⟩
        have hdom : π (S.invFun i₀ u) ∈ T2.dom j₀ := (hu.2.2).2.1
        refine ⟨hdom, ⟨u, hu, ?_⟩⟩
        change φ₀ u = T2.toFun j₀ (π (S.invFun i₀ u)); rfl
      · rintro ⟨hy, ⟨u, hu, hfu⟩⟩
        refine ⟨S.invFun i₀ u, ⟨u, hu, rfl⟩, ?_⟩
        have hdom : π (S.invFun i₀ u) ∈ T2.dom j₀ := (hu.2.2).2.1
        have hval : T2.toFun j₀ (π (S.invFun i₀ u)) = T2.toFun j₀ y := hfu
        rw [← T2.left_inv j₀ hdom, hval, T2.left_inv j₀ hy]
    have hπW_open : IsOpen (π '' W) := by
      rw [hπW_eq]; exact (T2.toFun_cont j₀).isOpen_inter_preimage (T2.dom_open j₀) hV_open
    let sec : T2.carrier → S.carrier := fun y => S.invFun i₀ (eLoc.symm (T2.toFun j₀ y))
    have hsec_maps : ∀ y ∈ π '' W, sec y ∈ W ∧ π (sec y) = y := by
      intro y hy
      rw [hπW_eq] at hy
      obtain ⟨u, hu, hfu⟩ := hy.2
      have hfu' : eLoc u = T2.toFun j₀ y := hfu
      have hsymm : eLoc.symm (T2.toFun j₀ y) = u := by
        rw [← hfu']; exact eLoc.left_inv hu.1
      refine ⟨⟨u, hu, by dsimp only [sec]; rw [hsymm]⟩, ?_⟩
      dsimp only [sec]; rw [hsymm]
      have hdom : π (S.invFun i₀ u) ∈ T2.dom j₀ := (hu.2.2).2.1
      have hval : T2.toFun j₀ (π (S.invFun i₀ u)) = T2.toFun j₀ y := hfu
      rw [← T2.left_inv j₀ hdom, hval, T2.left_inv j₀ hy.1]
    have hsec_left : ∀ q ∈ W, sec (π q) = q := by
      rintro q ⟨u, hu, rfl⟩
      dsimp only [sec]
      have hsymm : eLoc.symm (T2.toFun j₀ (π (S.invFun i₀ u))) = u := eLoc.left_inv hu.1
      rw [hsymm]
    have hsec_cont : ContinuousOn sec (π '' W) := by
      have h1 : ContinuousOn (fun y => eLoc.symm (T2.toFun j₀ y)) (π '' W) :=
        eLoc.continuousOn_symm.comp ((T2.toFun_cont j₀).mono (fun y hy => (hπW_eq ▸ hy).1))
          (fun y hy => by
            obtain ⟨u, hu, hfu⟩ := (hπW_eq ▸ hy).2
            change T2.toFun j₀ y ∈ eLoc.target
            exact hfu ▸ eLoc.map_source hu.1)
      exact (S.invFun_cont i₀).comp h1 (fun y hy => by
        obtain ⟨u, hu, hfu⟩ := (hπW_eq ▸ hy).2
        have : eLoc.symm (T2.toFun j₀ y) = u := by rw [← hfu]; exact eLoc.left_inv hu.1
        change eLoc.symm (T2.toFun j₀ y) ∈ S.target i₀
        rw [this]; exact hu.2.1)
    have hsec_an : AnalyticAt ℝ (fun v => S.toFun i₀ (sec (T2.invFun j₀ v))) (T2.toFun j₀ (π q₀)) := by
      have hv₀ : T2.toFun j₀ (π q₀) = φ₀ u₀ := by dsimp only [φ₀, u₀]; rw [S.left_inv i₀ hi₀]
      have hopen_v : IsOpen (T2.target j₀ ∩ T2.invFun j₀ ⁻¹' (π '' W)) :=
        (T2.invFun_cont j₀).isOpen_inter_preimage (T2.target_open j₀) hπW_open
      have hv₀_mem : T2.toFun j₀ (π q₀) ∈ T2.target j₀ ∩ T2.invFun j₀ ⁻¹' (π '' W) :=
        ⟨T2.mapsTo_toFun j₀ hπq₀_dom, by change T2.invFun j₀ (T2.toFun j₀ (π q₀)) ∈ π '' W; rw [T2.left_inv j₀ hπq₀_dom]; exact ⟨q₀, hq₀_W, rfl⟩⟩
      have hev : (fun v => S.toFun i₀ (sec (T2.invFun j₀ v))) =ᶠ[𝓝 (T2.toFun j₀ (π q₀))] eLoc.symm := by
        filter_upwards [hopen_v.mem_nhds hv₀_mem] with v hv
        dsimp only [sec]
        rw [T2.right_inv j₀ hv.1]
        obtain ⟨u, hu, hfu⟩ := (hπW_eq ▸ hv.2).2
        have hsymm : eLoc.symm v = u := by
          rw [← T2.right_inv j₀ hv.1, ← hfu]; exact eLoc.left_inv hu.1
        rw [hsymm, S.right_inv i₀ hu.2.1]
      exact (hv₀ ▸ hinv_an).congr hev.symm
    exact ⟨W, sec, i₀, j₀, hW_open, hq₀_W, fun q hq => (hW_sub_W₀ hq).1.2, hW_disj,
      hπW_open, fun y hy => (hπW_eq ▸ hy).1, fun y hy => by
        obtain ⟨q, hq, rfl⟩ := hy; exact (hW_sub_W₀ hq).2.2,
      hsec_cont, hsec_maps, hsec_left, hsec_an⟩
  -- Helper: covering path lifting for `π` over `T2 \ B`:
  have hcov_lift : ∀ (γ : ℝ → T2.carrier) (q₀ : S.carrier),
      Continuous γ → (∀ t, γ t ∉ B) → π q₀ = γ 0 →
      ∃! γS : ℝ → S.carrier, Continuous γS ∧ γS 0 = q₀ ∧ ∀ t, π (γS t) = γ t := by
    intro γ q₀ hγ_cont hγ_notB hπq₀
    let S' := {q : S.carrier // π q ∉ B}
    let T' := {y : T2.carrier // y ∉ B}
    let π' : S' → T' := fun q => ⟨π q.1, q.2⟩
    let ι' : S' → S' := fun q => ⟨ι q.1, by rw [hπ_ι]; exact q.2⟩
    have hπ'_cont : Continuous π' := (hπ_cont.comp continuous_subtypeVal).subtype_mk _
    have hι'_cont : Continuous ι' := (hι_cont.comp continuous_subtypeVal).subtype_mk _
    have hπ'_surj : Function.Surjective π' := fun y => by
      obtain ⟨q, hq⟩ := hπ_surj y.1
      exact ⟨⟨q, hq.symm ▸ y.2⟩, Subtype.ext hq⟩
    have htriv : ∀ q : S', ∃ (W' : Set S') (s' : T' → S'),
        IsOpen W' ∧ q ∈ W' ∧ Disjoint W' (ι' '' W') ∧ IsOpen (π' '' W') ∧
        ContinuousOn s' (π' '' W') ∧ (∀ y ∈ π' '' W', s' y ∈ W' ∧ π' (s' y) = y) ∧
        (∀ r ∈ W', s' (π' r) = r) := by
      intro q
      obtain ⟨W, sec, _, _, hW_open, hqW, _, hW_disj, hπW_open, _, _, hsec_cont, hsec_maps, hsec_left, _⟩ :=
        hlocal_sec q.1 q.2
      let W' : Set S' := Subtype.val ⁻¹' W
      let s' : T' → S' := fun y =>
        if h : y.1 ∈ π '' W then ⟨sec y.1, by rw [(hsec_maps y.1 h).2]; exact y.2⟩ else q
      have hπ'W' : π' '' W' = Subtype.val ⁻¹' (π '' W) := by
        ext y; constructor
        · rintro ⟨a, haW, rfl⟩; exact ⟨a.1, haW, rfl⟩
        · rintro ⟨a, haW, hπa⟩; exact ⟨⟨a, hπa.symm ▸ y.2⟩, haW, Subtype.ext hπa⟩
      refine ⟨W', s', hW_open.preimage continuous_subtypeVal, hqW, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Set.disjoint_left]; rintro a ha ⟨b, hb, rfl⟩
        exact Set.disjoint_left.mp hW_disj ha ⟨b.1, hb, rfl⟩
      · rw [hπ'W']; exact hπW_open.preimage continuous_subtypeVal
      · rw [hπ'W', continuousOn_iff_continuous_restrict]
        have h1 : Continuous (fun y : (Subtype.val ⁻¹' (π '' W) : Set T') => sec y.1.1) :=
          (hsec_cont.comp continuous_subtypeVal.continuousOn (fun _ h => h)).restrict
        refine (h1.subtype_mk (fun y => by rw [(hsec_maps y.1.1 y.2).2]; exact y.1.2)).congr fun y => ?_
        have hy2 : y.1.1 ∈ π '' W := y.2
        change (⟨sec y.1.1, _⟩ : S') = s' y.1
        dsimp only [s']; rw [dif_pos hy2]
      · intro y hy; rw [hπ'W'] at hy
        have hy' : y.1 ∈ π '' W := hy
        dsimp only [s']; rw [dif_pos hy']
        exact ⟨(hsec_maps y.1 hy').1, Subtype.ext (hsec_maps y.1 hy').2⟩
      · intro r hr
        have hπr : π r.1 ∈ π '' W := ⟨r.1, hr, rfl⟩
        dsimp only [s']; rw [dif_pos hπr]
        exact Subtype.ext (hsec_left r.1 hr)
    obtain ⟨γ', hγ'_cont, hγ'_0, hγ'_π⟩ :=
      doubleCover_path_lift hπ'_cont hι'_cont hπ'_surj (fun q => Subtype.ext (hι_inv q.1))
        (fun q h => by
          have h1 := congrArg (fun r : S' => wFun r.1) h
          dsimp only [ι', wFun, ι] at h1; rw [eS.apply_symm_apply] at h1
          have hre : -(wFun q.1).re = (wFun q.1).re := congrArg Complex.re h1
          have him : -(wFun q.1).im = (wFun q.1).im := congrArg Complex.im h1
          exact hw_ne_of_notB q.1 q.2 (Complex.ext (by simp; linarith) (by simp; linarith)))
        (fun a b => by
          constructor
          · intro h
            rcases (hπ_fib a.1 b.1).mp (congrArg Subtype.val h) with h1 | h2
            · exact Or.inl (Subtype.ext h1)
            · exact Or.inr (Subtype.ext h2)
          · rintro (rfl | rfl)
            · rfl
            · exact Subtype.ext (hπ_ι b.1))
        htriv (hγ_cont.subtype_mk hγ_notB) (x₀ := ⟨q₀, hπq₀.symm ▸ hγ_notB 0⟩) (Subtype.ext hπq₀)
    refine ⟨fun t => (γ' t).1, ⟨continuous_subtypeVal.comp hγ'_cont, congrArg Subtype.val hγ'_0,
      fun t => congrArg Subtype.val (hγ'_π t)⟩, fun γ₂ ⟨h2c, h20, h2π⟩ => ?_⟩
    -- Uniqueness of continuous path lift via clopenness of `{t | γ₂ t = (γ' t).1}` in `ℝ`:
    let EqS : Set ℝ := {t | γ₂ t = (γ' t).1}
    have hEq_closed : IsClosed EqS := isClosed_eq h2c (continuous_subtypeVal.comp hγ'_cont)
    have hEq_open : IsOpen EqS := by
      rw [Metric.isOpen_iff]; intro t₀ ht₀
      have ht₀_eq : γ₂ t₀ = (γ' t₀).1 := ht₀
      obtain ⟨W, _, _, _, hW_open, hqW, _, hW_disj, _, _, _, _, _, _, _⟩ :=
        hlocal_sec (γ' t₀).1 (γ' t₀).2
      have hopen_t : IsOpen ((γ₂ ⁻¹' W) ∩ ((fun t => (γ' t).1) ⁻¹' W)) :=
        (hW_open.preimage h2c).inter (hW_open.preimage (continuous_subtypeVal.comp hγ'_cont))
      obtain ⟨ε, hε_pos, hε⟩ := Metric.isOpen_iff.mp hopen_t t₀ ⟨by change γ₂ t₀ ∈ W; rw [ht₀_eq]; exact hqW, hqW⟩
      refine ⟨ε, hε_pos, fun t ht => ?_⟩
      have hmem := hε ht
      have hπeq : π (γ₂ t) = π (γ' t).1 := (h2π t).trans (congrArg Subtype.val (hγ'_π t)).symm
      rcases (hπ_fib (γ₂ t) (γ' t).1).mp hπeq with heq | hιeq
      · exact heq
      · exfalso; exact Set.disjoint_left.mp hW_disj hmem.1 ⟨(γ' t).1, hmem.2, hιeq.symm⟩
    have hEq_univ : EqS = Set.univ := isClopen_iff.mp ⟨hEq_closed, hEq_open⟩ |>.resolve_left
      (Set.Nonempty.ne_empty ⟨0, by change γ₂ 0 = (γ' 0).1; rw [h20, congrArg Subtype.val hγ'_0]⟩)
    funext t; have ht : t ∈ EqS := by rw [hEq_univ]; exact mem_univ t
    exact ht
  -- Helper: reparametrize any integral curve `γ` of `XT` starting in `Bᶜ` and lift it to a global integral curve of `XS`!
  have hlift_curve : ∀ (γ : ℝ → T2.carrier) (q₀ : S.carrier),
      IsIntegralCurve XT γ → π q₀ = γ 0 → γ 0 ∉ B →
      ∃ (t_of_u : ℝ → ℝ) (γS : ℝ → S.carrier),
        t_of_u 0 = 0 ∧ StrictMono t_of_u ∧ Continuous t_of_u ∧
        (∀ u, γ (t_of_u u) ∉ B) ∧
        (∀ T : ℝ, (∀ s ∈ uIcc 0 T, γ s ∉ B) → t_of_u (∫ s in (0 : ℝ)..T, (branchNorm (γ s))⁻¹) = T) ∧
        IsIntegralCurve XS γS ∧ γS 0 = q₀ ∧ ∀ u, π (γS u) = γ (t_of_u u) := by
    intro γ q₀ hγ hπq₀ hγ0
    let f : ℝ → ℝ := fun t => branchNorm (γ t)
    have hf_cont : Continuous f := hbranchNorm_cont.comp hγ.1
    have hf_nn : ∀ t, 0 ≤ f t := fun t => norm_nonneg _
    have hf_0 : 0 < f 0 := (hbranchNorm_pos_iff (γ 0)).mpr hγ0
    have hf_bdd : ∀ t, f t ≤ M_bp := fun t => hM_bp (γ t)
    have hf_lip : ∀ t₁ t₂, |f t₁ - f t₂| ≤ L_bp * |t₁ - t₂| := fun t₁ t₂ =>
      le_trans (abs_norm_sub_norm_le _ _) ((hbp_lip γ hγ).2 t₁ t₂)
    obtain ⟨t_of_u, ht0, ht_mono, ht_cont, ht_pos, ht_deriv, ht_inv⟩ :=
      time_rescale_bijection hf_cont hf_nn hf_0 hM_bp_pos hf_bdd hL_bp_pos hf_lip
    have hγt_notB : ∀ u, γ (t_of_u u) ∉ B := fun u => (hbranchNorm_pos_iff _).mp (ht_pos u)
    obtain ⟨γS, ⟨hγS_cont, hγS_0, hγS_π⟩, _⟩ :=
      hcov_lift (fun u => γ (t_of_u u)) q₀ (hγ.1.comp ht_cont) hγt_notB (by rw [ht0]; exact hπq₀)
    have hγS_ic : IsIntegralCurve XS γS := by
      refine ⟨hγS_cont, fun u i hi => ?_⟩
      set v := S.toFun i (γS u)
      have hv : v ∈ S.target i := S.mapsTo_toFun i hi
      obtain ⟨j, hdom, hφ_an, hdet_ne, _⟩ := hcharts i v hv
      have hπv_eq : π (S.invFun i v) = γ (t_of_u u) := by dsimp only [v]; rw [S.left_inv i hi, hγS_π u]
      have hw_ne : wChart i v ≠ 0 := by
        dsimp only [wChart, v]; rw [S.left_inv i hi]; exact hw_ne_of_notB (γS u) (by rw [hγS_π u]; exact hγt_notB u)
      have hdom_γ : γ (t_of_u u) ∈ T2.dom j := hπv_eq ▸ hdom
      -- Locally near `u`, `T2.toFun j (γ (t_of_u r)) = φ (S.toFun i (γS r))` where `φ = T2.toFun j ∘ π ∘ S.invFun i` is a local diffeo:
      let φ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y => T2.toFun j (π (S.invFun i y))
      have hDφ : (fderiv ℝ φ v).toLinearMap.det ≠ 0 := hdet_ne hw_ne
      let Lφ : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ) := cle2OfDetNeZero (fderiv ℝ φ v) hDφ
      have hcd : ContDiffAt ℝ ⊤ φ v := hφ_an.contDiffAt
      have hf' : HasFDerivAt φ (Lφ : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) v := hφ_an.differentiableAt.hasFDerivAt
      let eL := hcd.toOpenPartialHomeomorph φ hf' (by simp)
      have hev_left : (fun r => S.toFun i (γS r)) =ᶠ[𝓝 u] fun r => eL.symm (T2.toFun j (γ (t_of_u r))) := by
        have hnhds1 : {r | γS r ∈ S.dom i} ∈ 𝓝 u := hγS_cont.continuousAt.preimage_mem_nhds ((S.dom_open i).mem_nhds hi)
        have hcont_S : ContinuousAt (fun r => S.toFun i (γS r)) u :=
          ((S.toFun_cont i).continuousAt ((S.dom_open i).mem_nhds hi)).comp hγS_cont.continuousAt
        have hnhds2 : {r | S.toFun i (γS r) ∈ eL.source} ∈ 𝓝 u :=
          hcont_S.preimage_mem_nhds (eL.open_source.mem_nhds (hcd.mem_toOpenPartialHomeomorph_source hf' (by simp)))
        filter_upwards [Filter.inter_mem hnhds1 hnhds2] with r ⟨hr1, hr2⟩
        have hφr : φ (S.toFun i (γS r)) = T2.toFun j (γ (t_of_u r)) := by
          dsimp only [φ]; rw [S.left_inv i hr1, hγS_π r]
        rw [← hφr]; exact (eL.left_inv hr2).symm
      have hd_γt : HasDerivAt (fun r => T2.toFun j (γ (t_of_u r)))
          (f (t_of_u u) • XT.localVec j (T2.toFun j (γ (t_of_u u)))) u := by
        have h1 := (hγ.2 (t_of_u u) j hdom_γ).scomp u (ht_deriv u)
        simpa [Function.comp_def] using h1
      have hd_symm : HasFDerivAt eL.symm (Lφ.symm : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) (φ v) := by
        have hdiff_symm : DifferentiableAt ℝ eL.symm (φ v) :=
          ((hcd.to_localInverse hf' (by simp)).analyticAt).differentiableAt
        have hev_id : (fun z => eL.symm (φ z)) =ᶠ[𝓝 v] id := by
          filter_upwards [eL.open_source.mem_nhds (hcd.mem_toOpenPartialHomeomorph_source hf' (by simp))] with z hz
          exact eL.left_inv hz
        have hcomp_id : (fderiv ℝ eL.symm (φ v)).comp (Lφ : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) =
            ContinuousLinearMap.id ℝ (Fin 2 → ℝ) :=
          ((hdiff_symm.hasFDerivAt.comp v hf').congr_of_eventuallyEq hev_id.symm).unique (hasFDerivAt_id v)
        have hf_eq : fderiv ℝ eL.symm (φ v) = (Lφ.symm : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) := by
          refine ContinuousLinearMap.ext fun z => ?_
          calc fderiv ℝ eL.symm (φ v) z = ((fderiv ℝ eL.symm (φ v)).comp (Lφ : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))) (Lφ.symm z) := by
                change fderiv ℝ eL.symm (φ v) z = fderiv ℝ eL.symm (φ v) (Lφ (Lφ.symm z))
                rw [Lφ.apply_symm_apply]
            _ = (Lφ.symm : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) z := by rw [hcomp_id]; rfl
        rw [← hf_eq]; exact hdiff_symm.hasFDerivAt
      have hφv_eq : φ v = T2.toFun j (γ (t_of_u u)) := by dsimp only [φ]; rw [hπv_eq]
      rw [hφv_eq] at hd_symm
      have hd_comp := (hd_symm.comp_hasDerivAt u hd_γt).congr_of_eventuallyEq hev_left
      have hval : (Lφ.symm : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) (f (t_of_u u) • XT.localVec j (T2.toFun j (γ (t_of_u u)))) =
          XS.localVec i v := by
        rw [hXS_eq_unbr i j v hv hw_ne hdom hφ_an, hπv_eq]
        have hf_eq : f (t_of_u u) = Complex.normSq (wChart i v) := by
          dsimp only [f, wChart, v]; rw [← hγS_π u, hbranchNorm_eq, S.left_inv i hi]
        rw [hf_eq]; rfl
      rwa [hval] at hd_comp
    exact ⟨t_of_u, γS, ht0, ht_mono, ht_cont, hγt_notB, fun T hT => ht_inv T (fun s hs => (hbranchNorm_pos_iff _).mpr (hT s hs)),
      hγS_ic, hγS_0, hγS_π⟩
  -- Lift each hyperbolic periodic orbit `O ⊆ Bᶜ` of `XT` to a hyperbolic periodic orbit `O_S` of `XS` with `π '' O_S = O`!
  have hlift_orbit : ∀ O : Set T2.carrier, IsHyperbolicPeriodicOrbit XT O → Disjoint O B →
      ∃ O_S : Set S.carrier, IsHyperbolicPeriodicOrbit XS O_S ∧ π '' O_S = O := by
    intro O hO hO_disj
    have hO_notB : ∀ y ∈ O, y ∉ B := fun y hy => Set.disjoint_left.mp hO_disj hy
    obtain ⟨⟨hO_per, W_T, hWT_open, hO_sub_WT, hWT_iso⟩, r, δ, hret, hr_hyp⟩ := hO
    obtain ⟨hδ_pos, δ', hδ'_pos, hδ'_le, hr_an, hr0, hr_d0, j, σ, τ, γ,
      hσ_tgt, hσ_an, hσ0_O, hdet_σ, hτ_cont, hτ_pos, hr_maps, hγ_props, hγ0_per, hγ0_range⟩ := hret
    -- Pick a basepoint `q₀ ∈ S` above `T2.invFun j (σ 0) ∈ O`:
    obtain ⟨q₀, hπq₀⟩ := hπ_surj (T2.invFun j (σ 0))
    have hq₀_notB : π q₀ ∉ B := hπq₀ ▸ hO_notB _ hσ0_O
    obtain ⟨Wloc, sec, i₀, j₀, hWloc_open, hq₀_Wloc, hWloc_dom, hWloc_disj,
      hπWloc_open, hπWloc_dom, hπWloc_notB, hsec_cont, hsec_maps, hsec_left, hsec_an⟩ :=
      hlocal_sec q₀ hq₀_notB
    -- Lift `γ 0` starting at `q₀`:
    obtain ⟨t_of_u0, γS0, ht0_0, ht0_mono, ht0_cont, _, ht0_inv, hγS0_ic, hγS0_0, hγS0_π⟩ :=
      hlift_curve (γ 0) q₀ (hγ_props 0 ⟨neg_lt_zero.mpr hδ'_pos, hδ'_pos⟩).1
        (hπq₀.trans (hγ_props 0 ⟨neg_lt_zero.mpr hδ'_pos, hδ'_pos⟩).2.1.symm)
        (by rw [(hγ_props 0 ⟨neg_lt_zero.mpr hδ'_pos, hδ'_pos⟩).2.1]; exact hO_notB _ hσ0_O)
    set U1 : ℝ := ∫ s in (0 : ℝ)..(τ 0), (branchNorm (γ 0 s))⁻¹
    have hU1_pos : 0 < U1 := by
      have hT0_pos : 0 < τ 0 := hτ_pos 0 ⟨neg_lt_zero.mpr hδ'_pos, hδ'_pos⟩
      have hcont_f : ContinuousOn (fun s => (branchNorm (γ 0 s))⁻¹) (Icc 0 (τ 0)) :=
        (hbranchNorm_cont.comp (hγ_props 0 ⟨neg_lt_zero.mpr hδ'_pos, hδ'_pos⟩).1.1).continuousOn.inv₀
          (fun s _ => ne_of_gt ((hbranchNorm_pos_iff _).mpr (hO_notB _ (hγ0_range ▸ ⟨s, rfl⟩))))
      have hle : (∫ _ in (0 : ℝ)..(τ 0), (M_bp : ℝ)⁻¹) ≤ U1 :=
        intervalIntegral.integral_mono_on (le_of_lt hT0_pos) intervalIntegrable_const
          (hcont_f.intervalIntegrable_of_Icc (le_of_lt hT0_pos)) fun s _ =>
          inv_anti₀ ((hbranchNorm_pos_iff _).mpr (hO_notB _ (hγ0_range ▸ ⟨s, rfl⟩))) (hM_bp _)
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
      linarith [mul_pos hT0_pos (inv_pos.mpr hM_bp_pos)]
    have ht0_U1 : t_of_u0 U1 = τ 0 := ht0_inv (τ 0) (fun s _ => hO_notB _ (hγ0_range ▸ ⟨s, rfl⟩))
    have hπ_U1 : π (γS0 U1) = π q₀ := by
      rw [hγS0_π U1, ht0_U1, (hγ_props 0 ⟨neg_lt_zero.mpr hδ'_pos, hδ'_pos⟩).2.2.1, hr0, hπq₀]
    -- Either `γS0 U1 = q₀` (1-sheet period `U1`) or `γS0 U1 = ι q₀` (2-sheet period `U2 = 2 * U1`!):
    have hγS0_per : ∃ U > 0, Function.Periodic γS0 U ∧
        (γS0 U1 = q₀ ∧ U = U1 ∨ γS0 U1 = ι q₀ ∧ U = 2 * U1) := by
      rcases (hπ_fib (γS0 U1) q₀).mp hπ_U1 with h1 | h2
      · refine ⟨U1, hU1_pos, ?_, Or.inl ⟨h1, rfl⟩⟩
        have hsh := isIntegralCurve_shift hγS0_ic U1
        intro u; exact congrFun (integralCurve_unique hsh hγS0_ic (by rw [zero_add, hγS0_0]; exact h1)) u
      · -- Show `γS0 (2 * U1) = q₀`: since `π (γS0 (u + U1)) = γ 0 (t_of_u0 (u + U1)) = γ 0 (t_of_u0 u + τ 0) = γ 0 (t_of_u0 u) = π (ι (γS0 u))`,
        -- uniqueness of path lifting gives `γS0 (u + U1) = ι (γS0 u)` for all `u`!
        have ht0_shift : ∀ u, t_of_u0 (u + U1) = t_of_u0 u + τ 0 := by
          intro u
          -- Both `u ↦ t_of_u0 (u + U1)` and `u ↦ t_of_u0 u + τ 0` solve `t' = branchNorm (γ 0 t)` with value `τ 0` at `u = 0`...
          -- Even simpler: `∫_0^{t + τ 0} (f s)⁻¹ ds = U1 + ∫_0^t (f s)⁻¹ ds` by `hγ0_per`!
          have hint_eq : ∀ t : ℝ, ∫ s in (0 : ℝ)..(t + τ 0), (branchNorm (γ 0 s))⁻¹ =
              U1 + ∫ s in (0 : ℝ)..t, (branchNorm (γ 0 s))⁻¹ := by
            intro t
            have hcont_all : Continuous (fun s => (branchNorm (γ 0 s))⁻¹) :=
              (hbranchNorm_cont.comp (hγ_props 0 ⟨neg_lt_zero.mpr hδ'_pos, hδ'_pos⟩).1.1).inv₀
                (fun s => ne_of_gt ((hbranchNorm_pos_iff _).mpr (hO_notB _ (hγ0_range ▸ ⟨s, rfl⟩))))
            have hadd := intervalIntegral.integral_add_adjacent_intervals
              (hcont_all.intervalIntegrable (μ := MeasureTheory.volume) 0 (τ 0))
              (hcont_all.intervalIntegrable (μ := MeasureTheory.volume) (τ 0) (t + τ 0))
            dsimp only [U1]
            rw [← hadd]
            congr 1
            have hshift_int := intervalIntegral.integral_comp_add_right (f := fun s => (branchNorm (γ 0 s))⁻¹) (a := 0) (b := t) (τ 0)
            rw [zero_add] at hshift_int
            rw [← hshift_int]
            refine intervalIntegral.integral_congr fun s _ => ?_
            rw [hγ0_per s]
          have h1 := ht0_inv (t_of_u0 u + τ 0) (fun s _ => hO_notB _ (hγ0_range ▸ ⟨s, rfl⟩))
          rw [hint_eq (t_of_u0 u)] at h1
          have h2' := ht0_inv (t_of_u0 u) (fun s _ => hO_notB _ (hγ0_range ▸ ⟨s, rfl⟩))
          have hu_eq : ∫ s in (0 : ℝ)..(t_of_u0 u), (branchNorm (γ 0 s))⁻¹ = u :=
            ht0_mono.injective h2'
          rw [hu_eq, add_comm] at h1
          exact h1
        have hlift_ι : ∀ u, γS0 (u + U1) = ι (γS0 u) := by
          have huniq := (hcov_lift (fun u => γ 0 (t_of_u0 u)) (ι q₀)
            ((hγ_props 0 ⟨neg_lt_zero.mpr hδ'_pos, hδ'_pos⟩).1.1.comp ht0_cont)
            (fun u => hO_notB _ (hγ0_range ▸ ⟨t_of_u0 u, rfl⟩))
            (by rw [hπ_ι, ht0_0, (hγ_props 0 ⟨neg_lt_zero.mpr hδ'_pos, hδ'_pos⟩).2.1, hπq₀])).choose_spec.2
          have h1 := huniq (fun u => γS0 (u + U1))
            ⟨hγS0_ic.1.comp (continuous_id.add continuous_const), by dsimp only; rw [zero_add]; exact h2,
             fun u => by rw [hγS0_π, ht0_shift, hγ0_per]⟩
          have h2' := huniq (fun u => ι (γS0 u))
            ⟨hι_cont.comp hγS0_ic.1, by dsimp only; rw [hγS0_0], fun u => by rw [hπ_ι, hγS0_π]⟩
          intro u; exact congrFun (h1.trans h2'.symm) u
        refine ⟨2 * U1, by positivity, ?_, Or.inr ⟨h2, rfl⟩⟩
        intro u
        have hrew : u + 2 * U1 = (u + U1) + U1 := by ring
        rw [hrew, hlift_ι, hlift_ι, hι_inv]
    obtain ⟨U, hU_pos, hU_per, hU_cases⟩ := hγS0_per
    -- `π '' Set.range γS0 = O` and `Set.range γS0` is a periodic orbit of `XS`:
    have hπ_range : π '' Set.range γS0 = O := by
      rw [← hγ0_range]
      ext y; constructor
      · rintro ⟨_, ⟨u, rfl⟩, rfl⟩; rw [hγS0_π u]; exact ⟨t_of_u0 u, rfl⟩
      · rintro ⟨t, rfl⟩
        exact ⟨γS0 (∫ s in (0 : ℝ)..t, (branchNorm (γ 0 s))⁻¹), ⟨_, rfl⟩,
          by rw [hγS0_π, ht0_inv t (fun s _ => hO_notB _ (hγ0_range ▸ ⟨s, rfl⟩))]⟩
    have hO_S_per : IsPeriodicOrbit XS (Set.range γS0) := by
      refine ⟨γS0, U, hU_pos, hU_per, ?_, hγS0_ic, rfl⟩
      obtain ⟨t₁, t₂, hne⟩ := hO_per.choose_spec.choose_spec.2.2.1
      -- `O` has at least two distinct points, hence so does `Set.range γS0` (since `π '' Set.range γS0 = O`)!
      have hneO : ∃ y₁ ∈ O, ∃ y₂ ∈ O, y₁ ≠ y₂ := by
        obtain ⟨γ', _, _, _, ⟨a, b, hab⟩, _, hrg⟩ := hO_per
        exact ⟨γ' a, hrg ▸ ⟨a, rfl⟩, γ' b, hrg ▸ ⟨b, rfl⟩, hab⟩
      obtain ⟨y₁, hy1, y₂, hy2, hyne⟩ := hneO
      rw [← hπ_range] at hy1 hy2
      obtain ⟨_, ⟨u₁, rfl⟩, rfl⟩ := hy1
      obtain ⟨_, ⟨u₂, rfl⟩, rfl⟩ := hy2
      exact ⟨u₁, u₂, fun h => hyne (congrArg π h)⟩
    -- Isolation of `Set.range γS0`:
    have hO_S_iso : IsIsolatedPeriodicOrbit XS (Set.range γS0) := by
      refine ⟨hO_S_per, ?_⟩
      -- Any periodic orbit `O'` of `XS` inside `π⁻¹(W_T ∩ Bᶜ)` projects to a periodic orbit `π '' O'` of `XT` inside `W_T`,
      -- hence `π '' O' = O`, hence `O' ⊆ Set.range γS0 ∪ ι '' Set.range γS0`:
      have hproj_per : ∀ O' : Set S.carrier, IsPeriodicOrbit XS O' → O' ⊆ π ⁻¹' (W_T ∩ Bᶜ) → π '' O' = O := by
        intro O' hO' hsub'
        obtain ⟨η, T', hT', hper', ⟨a, b, hab⟩, hη_ic, rfl⟩ := hO'
        -- Reparametrize `π ∘ η` forward by `t(u) = ∫_0^u branchNorm (π (η r)) dr` (since `branchNorm > 0` on `O'`, `t : ℝ ≃ ℝ`!):
        let c : ℝ → ℝ := fun u => branchNorm (π (η u))
        have hc_cont : Continuous c := hbranchNorm_cont.comp (hπ_cont.comp hη_ic.1)
        have hc_pos : ∀ u, 0 < c u := fun u => (hbranchNorm_pos_iff _).mpr (hsub' ⟨u, rfl⟩).2
        have hc_per : Function.Periodic c T' := fun u => by dsimp only [c]; rw [hper' u]
        have hc_min : ∃ m > 0, ∀ u, m ≤ c u := by
          obtain ⟨umin, _, humin⟩ := isCompact_Icc.exists_isMinOn ⟨0, ⟨le_rfl, le_of_lt hT'⟩⟩ hc_cont.continuousOn
          refine ⟨c umin, hc_pos umin, fun u => ?_⟩
          set k : ℤ := ⌊u / T'⌋
          have hred : c u = c (u - (k : ℝ) * T') := by
            have hper_int : ∀ z : ℤ, ∀ x, c (x + (z : ℝ) * T') = c x := by
              intro z; induction z using Int.induction_on with
              | zero => intro x; simp
              | succ m ih =>
                intro x; have : x + (((m : ℤ) + 1 : ℤ) : ℝ) * T' = (x + ((m : ℤ) : ℝ) * T') + T' := by push_cast; ring
                rw [this, hc_per, ih]
              | pred m ih =>
                intro x; have h1 := hc_per (x + ((-(m : ℤ) - 1 : ℤ) : ℝ) * T')
                have h2 : x + ((-(m : ℤ) - 1 : ℤ) : ℝ) * T' + T' = x + ((-(m : ℤ) : ℤ) : ℝ) * T' := by push_cast; ring
                rw [h2, ih] at h1; exact h1.symm
            have := hper_int (-k) u; simpa [sub_eq_add_neg] using this.symm
          rw [hred]
          apply humin
          constructor
          · have := (le_div_iff₀ hT').mp (Int.floor_le (u / T')); linarith
          · have := (div_lt_iff₀ hT').mp (Int.lt_floor_add_one (u / T')); linarith
        obtain ⟨m_c, hm_c_pos, hm_c⟩ := hc_min
        let tFun : ℝ → ℝ := fun u => ∫ r in (0 : ℝ)..u, c r
        have htFun_deriv : ∀ u, HasDerivAt tFun (c u) u := fun u =>
          intervalIntegral.integral_hasDerivAt_right (hc_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 u)
            (hc_cont.stronglyMeasurableAtFilter _ _) hc_cont.continuousAt
        have htFun_mono : StrictMono tFun := strictMono_of_deriv_pos fun u => by rw [(htFun_deriv u).deriv]; exact hc_pos u
        have htFun_surj : Function.Surjective tFun := by
          intro y
          set R := (|y| + 1) / m_c
          have hR_pos : 0 < R := by positivity
          have hhi : y ≤ tFun R := by
            have h1 := intervalIntegral.integral_mono_on (le_of_lt hR_pos) intervalIntegrable_const
              (hc_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 R) (fun r _ => hm_c r)
            rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
            have hRm : R * m_c = |y| + 1 := by dsimp only [R]; field_simp [ne_of_gt hm_c_pos]
            rw [hRm] at h1; linarith [le_abs_self y]
          have hlo : tFun (-R) ≤ y := by
            have h1 := intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
              (hc_cont.intervalIntegrable (μ := MeasureTheory.volume) (-R) 0) (fun r _ => hm_c r)
            rw [intervalIntegral.integral_const, smul_eq_mul, zero_sub, neg_neg] at h1
            have hRm : R * m_c = |y| + 1 := by dsimp only [R]; field_simp [ne_of_gt hm_c_pos]
            rw [hRm] at h1
            have hsym : tFun (-R) = -(∫ r in (-R)..(0 : ℝ), c r) := by dsimp only [tFun]; rw [intervalIntegral.integral_symm]
            linarith [neg_abs_le y]
          obtain ⟨u, _, hu⟩ := intermediate_value_Icc (by linarith : -R ≤ R)
            (continuous_iff_continuousAt.mpr fun r => (htFun_deriv r).continuousAt).continuousOn ⟨hlo, hhi⟩
          exact ⟨u, hu⟩
        let uFun : ℝ → ℝ := (Equiv.ofBijective tFun ⟨htFun_mono.injective, htFun_surj⟩).symm
        have huFun_left : ∀ u, uFun (tFun u) = u := (Equiv.ofBijective tFun ⟨htFun_mono.injective, htFun_surj⟩).symm_apply_apply
        have huFun_right : ∀ t, tFun (uFun t) = t := (Equiv.ofBijective tFun ⟨htFun_mono.injective, htFun_surj⟩).apply_symm_apply
        have huFun_mono : StrictMono uFun := fun t₁ t₂ hlt => by
          by_contra hge; push_neg at hge
          have := htFun_mono.monotone hge; rw [huFun_right, huFun_right] at this; linarith
        have huFun_cont : Continuous uFun := by
          rw [continuous_iff_continuousAt]; intro t; rw [Metric.continuousAt_iff]; intro ε hε
          set u := uFun t
          have hlo : tFun (u - ε) < t := by rw [← huFun_right t]; exact htFun_mono (by linarith)
          have hhi : t < tFun (u + ε) := by rw [← huFun_right t]; exact htFun_mono (by linarith)
          refine ⟨min (t - tFun (u - ε)) (tFun (u + ε) - t), lt_min (by linarith) (by linarith), fun t' ht' => ?_⟩
          rw [Real.dist_eq, abs_lt] at ht' ⊢
          have h1 := huFun_mono (show tFun (u - ε) < t' by linarith [min_le_left (t - tFun (u - ε)) (tFun (u + ε) - t)])
          have h2 := huFun_mono (show t' < tFun (u + ε) by linarith [min_le_right (t - tFun (u - ε)) (tFun (u + ε) - t)])
          rw [huFun_left] at h1 h2; exact ⟨by linarith, by linarith⟩
        have huFun_deriv : ∀ t, HasDerivAt uFun (c (uFun t))⁻¹ t := fun t =>
          HasDerivAt.of_local_left_inverse huFun_cont.continuousAt (htFun_deriv (uFun t))
            (ne_of_gt (hc_pos _)) (Filter.Eventually.of_forall huFun_right)
        let γ_proj : ℝ → T2.carrier := fun t => π (η (uFun t))
        have hγ_proj_ic : IsIntegralCurve XT γ_proj := by
          refine ⟨hπ_cont.comp (hη_ic.1.comp huFun_cont), fun t j' hj' => ?_⟩
          obtain ⟨i, hi⟩ : ∃ i : S.idx, η (uFun t) ∈ S.dom i := Set.mem_iUnion.mp (by rw [S.cover]; exact mem_univ _)
          set v := S.toFun i (η (uFun t))
          have hv : v ∈ S.target i := S.mapsTo_toFun i hi
          obtain ⟨j₁, hdom₁, hφ₁_an, hdet₁, _⟩ := hcharts i v hv
          have hdom_j' : π (S.invFun i v) ∈ T2.dom j' := by dsimp only [v]; rw [S.left_inv i hi]; exact hj'
          have hφ'_an : AnalyticAt ℝ (fun y => T2.toFun j' (π (S.invFun i y))) v := by
            have htrans_mem : T2.toFun j₁ (π (S.invFun i v)) ∈ T2.transDom j₁ j' :=
              ⟨T2.mapsTo_toFun j₁ hdom₁, by change T2.invFun j₁ (T2.toFun j₁ (π (S.invFun i v))) ∈ T2.dom j'; rw [T2.left_inv j₁ hdom₁]; exact hdom_j'⟩
            have hopen1 : IsOpen (S.target i ∩ (fun y => π (S.invFun i y)) ⁻¹' T2.dom j₁) :=
              (hπ_cont.comp_continuousOn (S.invFun_cont i)).isOpen_inter_preimage (S.target_open i) (T2.dom_open j₁)
            have hev : (fun y => T2.toFun j' (π (S.invFun i y))) =ᶠ[𝓝 v]
                (T2.trans j₁ j') ∘ (fun y => T2.toFun j₁ (π (S.invFun i y))) := by
              filter_upwards [hopen1.mem_nhds ⟨hv, hdom₁⟩] with y hy
              change T2.toFun j' (π (S.invFun i y)) = T2.toFun j' (T2.invFun j₁ (T2.toFun j₁ (π (S.invFun i y))))
              rw [T2.left_inv j₁ hy.2]
            exact (AnalyticAt.comp (g := T2.trans j₁ j') (f := fun y => T2.toFun j₁ (π (S.invFun i y)))
              (T2.trans_analytic j₁ j' _ htrans_mem) hφ₁_an).congr hev.symm
          have hev_t : (fun s => T2.toFun j' (γ_proj s)) =ᶠ[𝓝 t]
              fun s => T2.toFun j' (π (S.invFun i (S.toFun i (η (uFun s))))) := by
            filter_upwards [(hη_ic.1.comp huFun_cont).continuousAt.preimage_mem_nhds ((S.dom_open i).mem_nhds hi)] with s hs
            have hs' : η (uFun s) ∈ S.dom i := hs
            dsimp only [γ_proj]; rw [S.left_inv i hs']
          have hd_S : HasDerivAt (fun s => S.toFun i (η (uFun s)))
              ((c (uFun t))⁻¹ • XS.localVec i v) t := by
            simpa [Function.comp_def] using (hη_ic.2 (uFun t) i hi).scomp t (huFun_deriv t)
          have hd_comp := (hφ'_an.differentiableAt.hasFDerivAt.comp_hasDerivAt t hd_S).congr_of_eventuallyEq hev_t
          have hw_ne : wChart i v ≠ 0 := by
            dsimp only [wChart, v]; rw [S.left_inv i hi]; exact hw_ne_of_notB _ (hsub' ⟨uFun t, rfl⟩).2
          have hDφ' : (fderiv ℝ (fun y => T2.toFun j' (π (S.invFun i y))) v).toLinearMap.det ≠ 0 := by
            set j₂ := Classical.choose (hcharts i v hv)
            have hspec := Classical.choose_spec (hcharts i v hv)
            have hopen1 : IsOpen (S.target i ∩ (fun y => π (S.invFun i y)) ⁻¹' T2.dom j₂) :=
              (hπ_cont.comp_continuousOn (S.invFun_cont i)).isOpen_inter_preimage (S.target_open i) (T2.dom_open j₂)
            have htm : T2.toFun j₂ (π (S.invFun i v)) ∈ T2.transDom j₂ j' :=
              ⟨T2.mapsTo_toFun j₂ hspec.1, by change T2.invFun j₂ (T2.toFun j₂ (π (S.invFun i v))) ∈ T2.dom j'; rw [T2.left_inv j₂ hspec.1]; exact hdom_j'⟩
            have hev' : (fun y => T2.toFun j' (π (S.invFun i y))) =ᶠ[𝓝 v]
                (T2.trans j₂ j') ∘ (fun y => T2.toFun j₂ (π (S.invFun i y))) := by
              filter_upwards [hopen1.mem_nhds ⟨hv, hspec.1⟩] with y hy
              change T2.toFun j' (π (S.invFun i y)) = T2.toFun j' (T2.invFun j₂ (T2.toFun j₂ (π (S.invFun i y))))
              rw [T2.left_inv j₂ hy.2]
            have hcomp' : HasFDerivAt (fun y => T2.toFun j' (π (S.invFun i y)))
                ((fderiv ℝ (T2.trans j₂ j') (T2.toFun j₂ (π (S.invFun i v)))).comp
                  (fderiv ℝ (fun y => T2.toFun j₂ (π (S.invFun i y))) v)) v :=
              ((T2.trans_analytic j₂ j' _ htm).differentiableAt.hasFDerivAt.comp v
                hspec.2.1.differentiableAt.hasFDerivAt).congr_of_eventuallyEq hev'
            rw [standardTorus2_fderiv_trans heT j₂ j' htm, ContinuousLinearMap.id_comp] at hcomp'
            have hd_eq : fderiv ℝ (fun y => T2.toFun j' (π (S.invFun i y))) v =
                fderiv ℝ (fun y => T2.toFun j₂ (π (S.invFun i y))) v := hcomp'.fderiv
            rw [hd_eq]; exact hspec.2.2.1 hw_ne
          rw [hXS_eq_unbr i j' v hv hw_ne hdom_j' hφ'_an, map_smul, apply_inv2 hDφ', smul_smul] at hd_comp
          have hc_eq : c (uFun t) = Complex.normSq (wChart i v) := by
            dsimp only [c, wChart, v]; rw [hbranchNorm_eq, S.left_inv i hi]
          rw [hc_eq, inv_mul_cancel₀ (Complex.normSq_pos.mpr hw_ne).ne', one_smul] at hd_comp
          have hpt : T2.toFun j' (π (S.invFun i v)) = T2.toFun j' (γ_proj t) := by
            dsimp only [v, γ_proj]; rw [S.left_inv i hi]
          rwa [hpt] at hd_comp
        have hT_proj_pos : 0 < tFun T' := by
          have h0 : tFun 0 = 0 := by dsimp only [tFun]; exact intervalIntegral.integral_same
          rw [← h0]; exact htFun_mono hT'
        have hγ_proj_per : Function.Periodic γ_proj (tFun T') := by
          intro t
          have ht_sh : tFun (uFun t + T') = t + tFun T' := by
            have hadd := intervalIntegral.integral_add_adjacent_intervals
              (hc_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 (uFun t))
              (hc_cont.intervalIntegrable (μ := MeasureTheory.volume) (uFun t) (uFun t + T'))
            have hu_r : ∫ r in (0 : ℝ)..(uFun t), c r = t := huFun_right t
            dsimp only [tFun] at hadd ⊢
            rw [← hadd, hu_r]
            congr 1
            have hd : ∀ r : ℝ, HasDerivAt (fun y => ∫ x in y..(y + T'), c x) 0 r := fun r => by
              have h1 : HasDerivAt (fun y => ∫ x in (0 : ℝ)..(y + T'), c x) (c (r + T')) r := by
                simpa [Function.comp_def, mul_one] using
                  (intervalIntegral.integral_hasDerivAt_right (hc_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 (r + T'))
                    (hc_cont.stronglyMeasurableAtFilter _ _) hc_cont.continuousAt).comp r ((hasDerivAt_id r).add_const T')
              have h2 : HasDerivAt (fun y => ∫ x in (0 : ℝ)..y, c x) (c r) r :=
                intervalIntegral.integral_hasDerivAt_right (hc_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 r)
                  (hc_cont.stronglyMeasurableAtFilter _ _) hc_cont.continuousAt
              have heq : (fun y => ∫ x in y..(y + T'), c x) = fun y => (∫ x in (0 : ℝ)..(y + T'), c x) - ∫ x in (0 : ℝ)..y, c x := by
                funext y
                have hadd' := intervalIntegral.integral_add_adjacent_intervals
                  (hc_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 y)
                  (hc_cont.intervalIntegrable (μ := MeasureTheory.volume) y (y + T'))
                linarith
              rw [heq]
              have hsub : HasDerivAt (fun y => (∫ x in (0 : ℝ)..(y + T'), c x) - ∫ x in (0 : ℝ)..y, c x) (c (r + T') - c r) r := h1.sub h2
              rwa [hc_per r, sub_self] at hsub
            simpa [zero_add] using is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt) (fun r => (hd r).deriv) (uFun t) 0
          have hu_sh : uFun (t + tFun T') = uFun t + T' := by rw [← ht_sh, huFun_left]
          dsimp only [γ_proj]; rw [hu_sh, hper']
        have hγ_proj_nc : ∃ t₁ t₂, γ_proj t₁ ≠ γ_proj t₂ := by
          -- If `γ_proj` were constant `y₀`, then `η` stays in the 2-element discrete fiber `π⁻¹({y₀})`, contradicting connectedness + `hab`!
          by_contra hconst; push Not at hconst
          have hsub_fib : Set.range η ⊆ {η 0, ι (η 0)} := by
            rintro _ ⟨u, rfl⟩
            have h1 := hconst (tFun u) (tFun 0)
            dsimp only [γ_proj] at h1; rw [huFun_left, huFun_left] at h1
            exact (hπ_fib (η u) (η 0)).mp h1
          have hconn : IsPreconnected (Set.range η) :=
            Set.image_univ ▸ isPreconnected_univ.image η hη_ic.1.continuousOn
          have hne_ι : η 0 ≠ ι (η 0) := by
            intro h; have h1 := congrArg wFun h; dsimp only [wFun, ι] at h1; rw [eS.apply_symm_apply] at h1; dsimp only at h1
            have hre := congrArg Complex.re h1
            have him := congrArg Complex.im h1
            simp only [Complex.neg_re, Complex.neg_im] at hre him
            exact hw_ne_of_notB (η 0) (hsub' ⟨0, rfl⟩).2 (Complex.ext (by dsimp only [wFun]; simp; linarith) (by dsimp only [wFun]; simp; linarith))
          obtain ⟨V₁, V₂, hV1, hV2, h0V1, hιV2, hdisj⟩ := t2_separation hne_ι
          have hsub_U : Set.range η ⊆ V₁ ∪ V₂ := fun x hx => by
            rcases hsub_fib hx with rfl | rfl
            · exact Or.inl h0V1
            · exact Or.inr hιV2
          have hne1 : (Set.range η ∩ V₁).Nonempty := ⟨η 0, ⟨0, rfl⟩, h0V1⟩
          have hne2 : (Set.range η ∩ V₂).Nonempty := by
            rcases hsub_fib ⟨a, rfl⟩ with ha0 | haι
            · rcases hsub_fib ⟨b, rfl⟩ with hb0 | hbι
              · exact absurd (ha0.trans hb0.symm) hab
              · exact ⟨η b, ⟨b, rfl⟩, hbι ▸ hιV2⟩
            · exact ⟨η a, ⟨a, rfl⟩, haι ▸ hιV2⟩
          obtain ⟨x, _, hx1, hx2⟩ := hconn V₁ V₂ hV1 hV2 hsub_U hne1 hne2
          exact Set.disjoint_left.mp hdisj hx1 hx2
        have hrange_eq : Set.range γ_proj = π '' Set.range η := by
          ext y; constructor
          · rintro ⟨t, rfl⟩; exact ⟨η (uFun t), ⟨uFun t, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨u, rfl⟩, rfl⟩; exact ⟨tFun u, by dsimp only [γ_proj]; rw [huFun_left]⟩
        have hper_proj : IsPeriodicOrbit XT (π '' Set.range η) :=
          ⟨γ_proj, tFun T', hT_proj_pos, hγ_proj_per, hγ_proj_nc, hγ_proj_ic, hrange_eq⟩
        exact hWT_iso (π '' Set.range η) hper_proj (fun y hy => by
          obtain ⟨x, hx, rfl⟩ := hy; exact (hsub' hx).1)
      -- Now isolate `Set.range γS0`: if `ι '' Set.range γS0 = Set.range γS0`, use `W_S = π⁻¹(W_T ∩ Bᶜ)`;
      -- otherwise `ι '' Set.range γS0` is compact & disjoint from `Set.range γS0`, so remove it!
      by_cases hself : ι '' Set.range γS0 = Set.range γS0
      · refine ⟨π ⁻¹' (W_T ∩ Bᶜ), (hWT_open.inter hB_fin.isClosed.isOpen_compl).preimage hπ_cont, ?_, ?_⟩
        · rintro _ ⟨u, rfl⟩; rw [mem_preimage, hγS0_π u]
          exact ⟨hO_sub_WT (hγ0_range ▸ ⟨t_of_u0 u, rfl⟩), hO_notB _ (hγ0_range ▸ ⟨t_of_u0 u, rfl⟩)⟩
        · intro O' hO' hsub'
          have hπO' := hproj_per O' hO' hsub'
          have hO'_saved := hO'
          obtain ⟨η', _, _, _, _, _, rfl⟩ := hO'
          have hmem : π (η' 0) ∈ O := hπO' ▸ ⟨η' 0, ⟨0, rfl⟩, rfl⟩
          rw [← hπ_range] at hmem
          obtain ⟨_, ⟨u, rfl⟩, hu_eq⟩ := hmem
          rcases (hπ_fib (η' 0) (γS0 u)).mp hu_eq.symm with heq | hιeq
          · by_contra hne
            exact Set.disjoint_left.mp (periodicOrbits_disjoint hO'_saved hO_S_per hne) ⟨0, rfl⟩ (heq ▸ ⟨u, rfl⟩)
          · have hmem' : η' 0 ∈ Set.range γS0 := hself ▸ ⟨γS0 u, ⟨u, rfl⟩, hιeq.symm⟩
            by_contra hne
            exact Set.disjoint_left.mp (periodicOrbits_disjoint hO'_saved hO_S_per hne) ⟨0, rfl⟩ hmem'
      · have hcomp_ι : IsClosed (ι '' Set.range γS0) := by
          have hrg : Set.range γS0 = γS0 '' Icc 0 U := by
            ext x; constructor
            · rintro ⟨u, rfl⟩
              set k : ℤ := ⌊u / U⌋
              refine ⟨u - (k : ℝ) * U, ⟨by have := (le_div_iff₀ hU_pos).mp (Int.floor_le (u / U)); linarith,
                by have := (div_lt_iff₀ hU_pos).mp (Int.lt_floor_add_one (u / U)); linarith⟩, ?_⟩
              have hper_int : ∀ z : ℤ, ∀ x, γS0 (x + (z : ℝ) * U) = γS0 x := by
                intro z; induction z using Int.induction_on with
                | zero => intro x; simp
                | succ m ih =>
                  intro x; have : x + (((m : ℤ) + 1 : ℤ) : ℝ) * U = (x + ((m : ℤ) : ℝ) * U) + U := by push_cast; ring
                  rw [this, hU_per, ih]
                | pred m ih =>
                  intro x; have h1 := hU_per (x + ((-(m : ℤ) - 1 : ℤ) : ℝ) * U)
                  have h2 : x + ((-(m : ℤ) - 1 : ℤ) : ℝ) * U + U = x + ((-(m : ℤ) : ℤ) : ℝ) * U := by push_cast; ring
                  rw [h2, ih] at h1; exact h1.symm
              simpa [sub_eq_add_neg] using hper_int (-k) u
            · rintro ⟨u, _, rfl⟩; exact ⟨u, rfl⟩
          rw [hrg]; exact ((isCompact_Icc.image hγS0_ic.1).image hι_cont).isClosed
        have hdisj_ι : Disjoint (Set.range γS0) (ι '' Set.range γS0) := by
          -- Notice `ι '' Set.range γS0` is ALSO a periodic orbit of `XS` (wait: check `hself`!), OR simply if `γS0 u₁ = ι (γS0 u₂)` then `γS0 (u + u₁ - u₂) = ι (γS0 u)` by path-lifting uniqueness!
          rw [Set.disjoint_left]
          rintro _ ⟨u₁, rfl⟩ ⟨_, ⟨u₂, rfl⟩, hu_eq⟩
          apply hself
          -- Since `π (γS0 u₁) = π (ι (γS0 u₂)) = π (γS0 u₂)`, `t_of_u0 u₁` and `t_of_u0 u₂` map to the same point on `O`,
          -- and `ι '' Set.range γS0` is an orbit of `XS`? Wait: `XS` is `ι`-invariant (`w(-w)² = w²`, `π ∘ ι = π`)!
          have hι_ic : IsIntegralCurve XS (fun u => ι (γS0 u)) := by
            obtain ⟨t_of_u', γS', _, ht'_mono, _, _, ht'_inv, hγS'_ic, hγS'_0, hγS'_π⟩ :=
              hlift_curve (γ 0) (ι q₀) (hγ_props 0 ⟨neg_lt_zero.mpr hδ'_pos, hδ'_pos⟩).1
                (by rw [hπ_ι, hπq₀, (hγ_props 0 ⟨neg_lt_zero.mpr hδ'_pos, hδ'_pos⟩).2.1])
                (by rw [(hγ_props 0 ⟨neg_lt_zero.mpr hδ'_pos, hδ'_pos⟩).2.1]; exact hO_notB _ hσ0_O)
            have htu_eq : t_of_u' = t_of_u0 := by
              funext u
              have h1 := ht'_inv (t_of_u' u) (fun s _ => hO_notB _ (hγ0_range ▸ ⟨s, rfl⟩))
              have hu_int : ∫ s in (0 : ℝ)..(t_of_u' u), (branchNorm (γ 0 s))⁻¹ = u :=
                ht'_mono.injective h1
              have h2 := ht0_inv (t_of_u' u) (fun s _ => hO_notB _ (hγ0_range ▸ ⟨s, rfl⟩))
              rw [hu_int] at h2; exact h2.symm
            have hγS'_eq : γS' = fun u => ι (γS0 u) := by
              have huniq := (hcov_lift (fun u => γ 0 (t_of_u0 u)) (ι q₀)
                ((hγ_props 0 ⟨neg_lt_zero.mpr hδ'_pos, hδ'_pos⟩).1.1.comp ht0_cont)
                (fun u => hO_notB _ (hγ0_range ▸ ⟨t_of_u0 u, rfl⟩))
                (by rw [hπ_ι, ht0_0, (hγ_props 0 ⟨neg_lt_zero.mpr hδ'_pos, hδ'_pos⟩).2.1, hπq₀])).choose_spec.2
              have ha := huniq γS' ⟨hγS'_ic.1, hγS'_0, fun u => by rw [hγS'_π u, htu_eq]⟩
              have hb := huniq (fun u => ι (γS0 u)) ⟨hι_cont.comp hγS0_ic.1, by dsimp only; rw [hγS0_0],
                fun u => by rw [hπ_ι, hγS0_π u]⟩
              exact ha.trans hb.symm
            rwa [← hγS'_eq]
          have hsh1 := isIntegralCurve_shift hγS0_ic u₁
          have hsh2 := isIntegralCurve_shift hι_ic u₂
          have hfun := integralCurve_unique hsh1 hsh2 (by rw [zero_add, zero_add]; exact hu_eq.symm)
          ext y; constructor
          · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
            exact ⟨u - u₂ + u₁, by
              have := congrFun hfun (u - u₂)
              simpa [sub_add_cancel] using this⟩
          · rintro ⟨u, rfl⟩
            exact ⟨γS0 (u - u₁ + u₂), ⟨u - u₁ + u₂, rfl⟩, by
              have := congrFun hfun (u - u₁)
              simpa [sub_add_cancel] using this.symm⟩
        refine ⟨π ⁻¹' (W_T ∩ Bᶜ) ∩ (ι '' Set.range γS0)ᶜ,
          ((hWT_open.inter hB_fin.isClosed.isOpen_compl).preimage hπ_cont).inter hcomp_ι.isOpen_compl, ?_, ?_⟩
        · rintro x hx; refine ⟨?_, Set.disjoint_left.mp hdisj_ι hx⟩
          obtain ⟨u, rfl⟩ := hx; rw [mem_preimage, hγS0_π u]
          exact ⟨hO_sub_WT (hγ0_range ▸ ⟨t_of_u0 u, rfl⟩), hO_notB _ (hγ0_range ▸ ⟨t_of_u0 u, rfl⟩)⟩
        · intro O' hO' hsub'
          have hπO' := hproj_per O' hO' (fun x hx => (hsub' hx).1)
          have hO'_saved := hO'
          obtain ⟨η', _, _, _, _, _, rfl⟩ := hO'
          have hmem : π (η' 0) ∈ O := hπO' ▸ ⟨η' 0, ⟨0, rfl⟩, rfl⟩
          rw [← hπ_range] at hmem
          obtain ⟨_, ⟨u, rfl⟩, hu_eq⟩ := hmem
          rcases (hπ_fib (η' 0) (γS0 u)).mp hu_eq.symm with heq | hιeq
          · by_contra hne
            exact Set.disjoint_left.mp (periodicOrbits_disjoint hO'_saved hO_S_per hne) ⟨0, rfl⟩ (heq ▸ ⟨u, rfl⟩)
          · exact absurd ⟨γS0 u, ⟨u, rfl⟩, hιeq.symm⟩ (hsub' ⟨0, rfl⟩).2
    -- Transverse first return for `Set.range γS0` on `S`:
    refine ⟨Set.range γS0, ⟨hO_S_iso, ?_⟩, hπ_range⟩
    -- Build analytic transverse section `σ_S(s) := S.toFun i₀ (sec (T2.invFun j (σ s)))` near `0`:
    let σ_S : ℝ → Fin 2 → ℝ := fun s => S.toFun i₀ (sec (T2.invFun j (σ s)))
    have hσ0_dom_j0 : T2.invFun j (σ 0) ∈ T2.dom j₀ := hπWloc_dom ⟨q₀, hq₀_Wloc, hπq₀⟩
    have hσ0_trans : σ 0 ∈ T2.transDom j j₀ :=
      ⟨hσ_tgt 0 ⟨neg_lt_zero.mpr hδ_pos, hδ_pos⟩, hσ0_dom_j0⟩
    have hσ_S_an0 : AnalyticAt ℝ σ_S 0 := by
      have hopen_t : IsOpen (T2.target j ∩ T2.invFun j ⁻¹' (π '' Wloc)) :=
        (T2.invFun_cont j).isOpen_inter_preimage (T2.target_open j) hπWloc_open
      have hσ0_mem : σ 0 ∈ T2.target j ∩ T2.invFun j ⁻¹' (π '' Wloc) :=
        ⟨hσ_tgt 0 ⟨neg_lt_zero.mpr hδ_pos, hδ_pos⟩, ⟨q₀, hq₀_Wloc, hπq₀⟩⟩
      have hsec_j_an : AnalyticAt ℝ (fun v => S.toFun i₀ (sec (T2.invFun j v))) (σ 0) := by
        have hcomp_an : AnalyticAt ℝ (fun v => S.toFun i₀ (sec (T2.invFun j₀ (T2.trans j j₀ v)))) (σ 0) := by
          have hpt : T2.trans j j₀ (σ 0) = T2.toFun j₀ (π q₀) := by
            unfold RealAnalyticManifold.trans; rw [hπq₀]
          exact (hpt ▸ hsec_an).comp (T2.trans_analytic j j₀ _ hσ0_trans)
        have hev : (fun v => S.toFun i₀ (sec (T2.invFun j v))) =ᶠ[𝓝 (σ 0)]
            fun v => S.toFun i₀ (sec (T2.invFun j₀ (T2.trans j j₀ v))) := by
          filter_upwards [hopen_t.mem_nhds hσ0_mem] with v hv
          unfold RealAnalyticManifold.trans
          rw [T2.left_inv j₀ (hπWloc_dom hv.2)]
        exact hcomp_an.congr hev.symm
      exact hsec_j_an.comp (hσ_an 0 ⟨neg_lt_zero.mpr hδ_pos, hδ_pos⟩)
    -- Shrink `δ_S ∈ (0, δ]` so `σ_S` is analytic on `Ioo (-δ_S) δ_S`, maps into `S.target i₀`,
    -- and `T2.invFun j (σ s) ∈ π '' Wloc` for all `s ∈ Ioo (-δ_S) δ_S`:
    have hσ_cont : ContinuousOn σ (Ioo (-δ) δ) := fun s hs => (hσ_an s hs).continuousAt.continuousWithinAt
    have hT2σ_cont : ContinuousOn (fun s => T2.invFun j (σ s)) (Ioo (-δ) δ) :=
      (T2.invFun_cont j).comp hσ_cont hσ_tgt
    have hopen_sW : {s | s ∈ Ioo (-δ) δ ∧ T2.invFun j (σ s) ∈ π '' Wloc} ∈ 𝓝 (0 : ℝ) := by
      have ho := hT2σ_cont.isOpen_inter_preimage isOpen_Ioo hπWloc_open
      exact ho.mem_nhds ⟨⟨neg_lt_zero.mpr hδ_pos, hδ_pos⟩, ⟨q₀, hq₀_Wloc, hπq₀⟩⟩
    obtain ⟨δ_S, hδS_pos, hδS_mem⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hopen_sW hσ_S_an0.eventually_analyticAt)
    have hδS_le : δ_S ≤ δ := by
      by_contra hgt; push Not at hgt
      have h1 := hδS_mem (show δ ∈ Metric.ball (0 : ℝ) δ_S by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; exact hgt)
      exact lt_irrefl δ h1.1.1.2
    have hσS_in_Wloc : ∀ s ∈ Ioo (-δ_S) δ_S, sec (T2.invFun j (σ s)) ∈ Wloc ∧ π (sec (T2.invFun j (σ s))) = T2.invFun j (σ s) := by
      intro s hs
      have hball : s ∈ Metric.ball (0 : ℝ) δ_S := by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact hs
      exact hsec_maps _ (hδS_mem hball).1.2
    have hσS_tgt : ∀ s ∈ Ioo (-δ_S) δ_S, σ_S s ∈ S.target i₀ := fun s hs =>
      S.mapsTo_toFun i₀ (hWloc_dom (hσS_in_Wloc s hs).1)
    have hσS_inv : ∀ s ∈ Ioo (-δ_S) δ_S, S.invFun i₀ (σ_S s) = sec (T2.invFun j (σ s)) := fun s hs =>
      S.left_inv i₀ (hWloc_dom (hσS_in_Wloc s hs).1)
    have hσS_an : AnalyticOnNhd ℝ σ_S (Ioo (-δ_S) δ_S) := fun s hs =>
      (hδS_mem (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact hs)).2
    have hσS0_eq : S.invFun i₀ (σ_S 0) = q₀ := by
      rw [hσS_inv 0 ⟨neg_lt_zero.mpr hδS_pos, hδS_pos⟩, ← hπq₀, hsec_left q₀ hq₀_Wloc]
    -- Transversality `det2 (deriv σ_S 0) (XS.localVec i₀ (σ_S 0)) ≠ 0`:
    have hdet_σS : det2 (deriv σ_S 0) (XS.localVec i₀ (σ_S 0)) ≠ 0 := by
      set uS0 := σ_S 0
      have huS0_tgt : uS0 ∈ S.target i₀ := hσS_tgt 0 ⟨neg_lt_zero.mpr hδS_pos, hδS_pos⟩
      have hπuS0 : π (S.invFun i₀ uS0) = T2.invFun j (σ 0) := by rw [hσS0_eq, hπq₀]
      have hdom_j : π (S.invFun i₀ uS0) ∈ T2.dom j := hπuS0 ▸ T2.mapsTo_invFun j (hσ_tgt 0 ⟨neg_lt_zero.mpr hδ_pos, hδ_pos⟩)
      obtain ⟨j₁, hdom₁, hφ₁_an, hdet₁, _⟩ := hcharts i₀ uS0 huS0_tgt
      have hφj_an : AnalyticAt ℝ (fun y => T2.toFun j (π (S.invFun i₀ y))) uS0 := by
        have htm : T2.toFun j₁ (π (S.invFun i₀ uS0)) ∈ T2.transDom j₁ j :=
          ⟨T2.mapsTo_toFun j₁ hdom₁, by change T2.invFun j₁ (T2.toFun j₁ (π (S.invFun i₀ uS0))) ∈ T2.dom j; rw [T2.left_inv j₁ hdom₁]; exact hdom_j⟩
        have hopen1 : IsOpen (S.target i₀ ∩ (fun y => π (S.invFun i₀ y)) ⁻¹' T2.dom j₁) :=
          (hπ_cont.comp_continuousOn (S.invFun_cont i₀)).isOpen_inter_preimage (S.target_open i₀) (T2.dom_open j₁)
        have hev : (fun y => T2.toFun j (π (S.invFun i₀ y))) =ᶠ[𝓝 uS0]
            (T2.trans j₁ j) ∘ (fun y => T2.toFun j₁ (π (S.invFun i₀ y))) := by
          filter_upwards [hopen1.mem_nhds ⟨huS0_tgt, hdom₁⟩] with y hy
          change T2.toFun j (π (S.invFun i₀ y)) = T2.toFun j (T2.invFun j₁ (T2.toFun j₁ (π (S.invFun i₀ y))))
          rw [T2.left_inv j₁ hy.2]
        exact (AnalyticAt.comp (g := T2.trans j₁ j) (f := fun y => T2.toFun j₁ (π (S.invFun i₀ y)))
          (T2.trans_analytic j₁ j _ htm) hφ₁_an).congr hev.symm
      have hw0_ne : wChart i₀ uS0 ≠ 0 := by dsimp only [wChart]; rw [hσS0_eq]; exact hw_ne_of_notB q₀ hq₀_notB
      have hDφ_det : (fderiv ℝ (fun y => T2.toFun j (π (S.invFun i₀ y))) uS0).toLinearMap.det ≠ 0 := by
        have htm : T2.toFun j₁ (π (S.invFun i₀ uS0)) ∈ T2.transDom j₁ j :=
          ⟨T2.mapsTo_toFun j₁ hdom₁, by change T2.invFun j₁ (T2.toFun j₁ (π (S.invFun i₀ uS0))) ∈ T2.dom j; rw [T2.left_inv j₁ hdom₁]; exact hdom_j⟩
        have hopen1 : IsOpen (S.target i₀ ∩ (fun y => π (S.invFun i₀ y)) ⁻¹' T2.dom j₁) :=
          (hπ_cont.comp_continuousOn (S.invFun_cont i₀)).isOpen_inter_preimage (S.target_open i₀) (T2.dom_open j₁)
        have hev : (fun y => T2.toFun j (π (S.invFun i₀ y))) =ᶠ[𝓝 uS0]
            (T2.trans j₁ j) ∘ (fun y => T2.toFun j₁ (π (S.invFun i₀ y))) := by
          filter_upwards [hopen1.mem_nhds ⟨huS0_tgt, hdom₁⟩] with y hy
          change T2.toFun j (π (S.invFun i₀ y)) = T2.toFun j (T2.invFun j₁ (T2.toFun j₁ (π (S.invFun i₀ y))))
          rw [T2.left_inv j₁ hy.2]
        have hcomp' : HasFDerivAt (fun y => T2.toFun j (π (S.invFun i₀ y)))
            ((fderiv ℝ (T2.trans j₁ j) (T2.toFun j₁ (π (S.invFun i₀ uS0)))).comp
              (fderiv ℝ (fun y => T2.toFun j₁ (π (S.invFun i₀ y))) uS0)) uS0 :=
          ((T2.trans_analytic j₁ j _ htm).differentiableAt.hasFDerivAt.comp uS0
            hφ₁_an.differentiableAt.hasFDerivAt).congr_of_eventuallyEq hev
        rw [standardTorus2_fderiv_trans heT j₁ j htm, ContinuousLinearMap.id_comp] at hcomp'
        rw [hcomp'.fderiv]; exact hdet₁ hw0_ne
      set L := fderiv ℝ (fun y => T2.toFun j (π (S.invFun i₀ y))) uS0
      have hL_XS : L (XS.localVec i₀ uS0) = Complex.normSq (wChart i₀ uS0) • XT.localVec j (σ 0) := by
        rw [hXS_eq_unbr i₀ j uS0 huS0_tgt hw0_ne hdom_j hφj_an, apply_inv2 hDφ_det,
          hπuS0, T2.right_inv j (hσ_tgt 0 ⟨neg_lt_zero.mpr hδ_pos, hδ_pos⟩)]
      have hL_dσ : L (deriv σ_S 0) = deriv σ 0 := by
        have hev : (fun s => T2.toFun j (π (S.invFun i₀ (σ_S s)))) =ᶠ[𝓝 (0 : ℝ)] σ := by
          filter_upwards [isOpen_Ioo.mem_nhds (⟨neg_lt_zero.mpr hδS_pos, hδS_pos⟩ : (0 : ℝ) ∈ Ioo (-δ_S) δ_S)] with s hs
          rw [hσS_inv s hs, (hσS_in_Wloc s hs).2, T2.right_inv j (hσ_tgt s ⟨by linarith [hs.1], by linarith [hs.2]⟩)]
        have hd1 : HasDerivAt (fun s => T2.toFun j (π (S.invFun i₀ (σ_S s)))) (L (deriv σ_S 0)) 0 := by
          simpa [Function.comp_def] using
            hφj_an.differentiableAt.hasFDerivAt.comp_hasDerivAt 0
              (hσS_an 0 ⟨neg_lt_zero.mpr hδS_pos, hδS_pos⟩).differentiableAt.hasDerivAt
        have hd2 : HasDerivAt σ (deriv σ 0) 0 := (hσ_an 0 ⟨neg_lt_zero.mpr hδ_pos, hδ_pos⟩).differentiableAt.hasDerivAt
        exact (hd1.congr_of_eventuallyEq hev.symm).unique hd2
      have hdet_eq := det2_linearMap_apply L.toLinearMap (deriv σ_S 0) (XS.localVec i₀ uS0)
      change det2 (L (deriv σ_S 0)) (L (XS.localVec i₀ uS0)) = L.toLinearMap.det * det2 (deriv σ_S 0) (XS.localVec i₀ uS0) at hdet_eq
      rw [hL_dσ, hL_XS] at hdet_eq
      have hsmul : det2 (deriv σ 0) (Complex.normSq (wChart i₀ uS0) • XT.localVec j (σ 0)) =
          Complex.normSq (wChart i₀ uS0) * det2 (deriv σ 0) (XT.localVec j (σ 0)) := by
        unfold det2; simp; ring
      rw [hsmul] at hdet_eq
      intro h0; rw [h0, mul_zero] at hdet_eq
      exact mul_ne_zero (Complex.normSq_pos.mpr hw0_ne).ne' hdet_σ hdet_eq
    -- Joint continuity of `(s, t) ↦ γ s t` on `Ioo (-δ') δ' ×ˢ Ici 0`:
    have hγ_joint : ContinuousOn (fun p : ℝ × ℝ => γ p.1 p.2) (Ioo (-δ') δ' ×ˢ Ici (0 : ℝ)) := by
      refine torus_integralCurve_continuous_init heT XT (fun s hs => (hγ_props s hs).1) ?_
      refine (hT2σ_cont.mono (Ioo_subset_Ioo (neg_le_neg hδ'_le) hδ'_le)).congr ?_
      intro s hs; exact (hγ_props s hs).2.1
    -- Tube lemma on `[0, 2 * τ 0 + 1]`: for `s` in a small `Ioo (-δ_stay) δ_stay`, `γ s t ∉ B` for all `t ∈ [0, 2 * τ 0 + 1]`:
    have hT0_pos : 0 < τ 0 := hτ_pos 0 ⟨neg_lt_zero.mpr hδ'_pos, hδ'_pos⟩
    have htube_stay : ∃ δ_stay > 0, δ_stay ≤ min δ' δ_S ∧
        ∀ s ∈ Ioo (-δ_stay) δ_stay, ∀ t ∈ Icc (0 : ℝ) (2 * τ 0 + 1), γ s t ∉ B := by
      have hB_open : IsOpen Bᶜ := hB_fin.isClosed.isOpen_compl
      have hpt : ∀ t ∈ Icc (0 : ℝ) (2 * τ 0 + 1),
          ∃ ε > 0, ∀ s ∈ Metric.ball (0 : ℝ) ε, ∀ t' ∈ Metric.ball t ε,
            s ∈ Ioo (-min δ' δ_S) (min δ' δ_S) → 0 ≤ t' → γ s t' ∉ B := by
        intro t ht
        have hmem : γ 0 t ∈ Bᶜ := hO_notB _ (hγ0_range ▸ ⟨t, rfl⟩)
        have hc := hγ_joint (0, t) ⟨⟨neg_lt_zero.mpr hδ'_pos, hδ'_pos⟩, ht.1⟩
        have hpre := hc.preimage_mem_nhdsWithin (hB_open.mem_nhds hmem)
        rw [nhdsWithin_prod_eq] at hpre
        obtain ⟨Us, hUs, Ut, hUt, hsub⟩ := Filter.mem_prod_iff.mp hpre
        rw [nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hδ'_pos, hδ'_pos⟩)] at hUs
        obtain ⟨ε₁, hε₁_pos, hε₁⟩ := Metric.mem_nhds_iff.mp hUs
        obtain ⟨ε₂, hε₂_pos, hε₂⟩ := Metric.mem_nhdsWithin_iff.mp hUt
        refine ⟨min ε₁ ε₂, lt_min hε₁_pos hε₂_pos, fun s hs t' ht' _ ht'0 => ?_⟩
        exact hsub (a := (s, t')) ⟨hε₁ (Metric.ball_subset_ball (min_le_left _ _) hs),
          hε₂ ⟨Metric.ball_subset_ball (min_le_right _ _) ht', ht'0⟩⟩
      let U : ℝ → Set ℝ := fun t => if h : t ∈ Icc (0 : ℝ) (2 * τ 0 + 1) then Metric.ball t (Classical.choose (hpt t h)) else ∅
      have hcov : Icc (0 : ℝ) (2 * τ 0 + 1) ⊆ ⋃ t ∈ Icc (0 : ℝ) (2 * τ 0 + 1), U t := by
        intro t ht; exact Set.mem_biUnion ht (by dsimp only [U]; rw [dif_pos ht]; exact Metric.mem_ball_self (Classical.choose_spec (hpt t ht)).1)
      obtain ⟨Fset, hFsub, hFfin, hFcov⟩ := isCompact_Icc.elim_finite_subcover_image
        (fun t ht => by dsimp only [U]; rw [dif_pos ht]; exact Metric.isOpen_ball) hcov
      let Ffin := hFfin.toFinset
      set δ_stay : ℝ := min (min δ' δ_S) (Ffin.inf' (by
        by_contra hemp
        have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) (2 * τ 0 + 1) := ⟨le_rfl, by linarith⟩
        obtain ⟨t₀, ht₀F, _⟩ := Set.mem_iUnion₂.mp (hFcov h0mem)
        exact Finset.notMem_empty t₀ ((Finset.not_nonempty_iff_eq_empty.mp hemp) ▸ (hFfin.mem_toFinset.mpr ht₀F)))
        fun t => if h : t ∈ Icc (0 : ℝ) (2 * τ 0 + 1) then Classical.choose (hpt t h) else 1)
      have hδ_stay_pos : 0 < δ_stay := by
        refine lt_min (lt_min hδ'_pos hδS_pos) ?_
        rw [Finset.lt_inf'_iff]; intro t ht
        have hti := hFsub (hFfin.mem_toFinset.mp ht); rw [dif_pos hti]; exact (Classical.choose_spec (hpt t hti)).1
      refine ⟨δ_stay, hδ_stay_pos, min_le_left _ _, fun s hs t ht => ?_⟩
      obtain ⟨t₀, ht₀F, htt₀⟩ := Set.mem_iUnion₂.mp (hFcov ht)
      have ht₀I := hFsub ht₀F
      dsimp only [U] at htt₀; rw [dif_pos ht₀I] at htt₀
      have hle_t₀ : δ_stay ≤ Classical.choose (hpt t₀ ht₀I) := by
        calc δ_stay ≤ Ffin.inf' _ _ := min_le_right _ _
          _ ≤ (if h : t₀ ∈ Icc (0 : ℝ) (2 * τ 0 + 1) then Classical.choose (hpt t₀ h) else 1) :=
              Finset.inf'_le _ (hFfin.mem_toFinset.mpr ht₀F)
          _ = Classical.choose (hpt t₀ ht₀I) := dif_pos ht₀I
      have hs_ball : s ∈ Metric.ball (0 : ℝ) (Classical.choose (hpt t₀ ht₀I)) := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hs_min : s ∈ Ioo (-min δ' δ_S) (min δ' δ_S) :=
        ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
      exact (Classical.choose_spec (hpt t₀ ht₀I)).2 s hs_ball t htt₀ hs_min ht.1
    obtain ⟨δ_stay, hδstay_pos, hδstay_le, hstay⟩ := htube_stay
    -- Lift `γ s` for each `s ∈ Ioo (-δ_stay) δ_stay` starting at `S.invFun i₀ (σ_S s)`:
    have hlift_s : ∀ s ∈ Ioo (-δ_stay) δ_stay,
        ∃ (t_of_u_s : ℝ → ℝ) (γS_s : ℝ → S.carrier),
          t_of_u_s 0 = 0 ∧ StrictMono t_of_u_s ∧ Continuous t_of_u_s ∧
          (∀ u, γ s (t_of_u_s u) ∉ B) ∧
          (∀ T : ℝ, (∀ r ∈ uIcc 0 T, γ s r ∉ B) →
            t_of_u_s (∫ r in (0 : ℝ)..T, (branchNorm (γ s r))⁻¹) = T) ∧
          IsIntegralCurve XS γS_s ∧ γS_s 0 = S.invFun i₀ (σ_S s) ∧
          ∀ u, π (γS_s u) = γ s (t_of_u_s u) := by
      intro s hs
      have hs' : s ∈ Ioo (-δ') δ' :=
        ⟨lt_of_le_of_lt (neg_le_neg (le_trans hδstay_le (min_le_left _ _))) hs.1,
         lt_of_lt_of_le hs.2 (le_trans hδstay_le (min_le_left _ _))⟩
      have hsS : s ∈ Ioo (-δ_S) δ_S :=
        ⟨lt_of_le_of_lt (neg_le_neg (le_trans hδstay_le (min_le_right _ _))) hs.1,
         lt_of_lt_of_le hs.2 (le_trans hδstay_le (min_le_right _ _))⟩
      exact hlift_curve (γ s) (S.invFun i₀ (σ_S s)) (hγ_props s hs').1
        (by rw [hσS_inv s hsS, (hσS_in_Wloc s hsS).2, (hγ_props s hs').2.1])
        (hstay s hs 0 ⟨le_rfl, by linarith⟩)
    let γS_fam : ℝ → ℝ → S.carrier := fun s =>
      if s = 0 then γS0 else if h : s ∈ Ioo (-δ_stay) δ_stay then (Classical.choose_spec (hlift_s s h)).choose else γS0
    let t_fam : ℝ → ℝ → ℝ := fun s =>
      if s = 0 then t_of_u0 else if h : s ∈ Ioo (-δ_stay) δ_stay then Classical.choose (hlift_s s h) else t_of_u0
    have hfam_spec : ∀ s ∈ Ioo (-δ_stay) δ_stay,
        t_fam s 0 = 0 ∧ StrictMono (t_fam s) ∧ Continuous (t_fam s) ∧
        (∀ u, γ s (t_fam s u) ∉ B) ∧
        (∀ T : ℝ, (∀ r ∈ uIcc 0 T, γ s r ∉ B) →
          t_fam s (∫ r in (0 : ℝ)..T, (branchNorm (γ s r))⁻¹) = T) ∧
        IsIntegralCurve XS (γS_fam s) ∧ γS_fam s 0 = S.invFun i₀ (σ_S s) ∧
        ∀ u, π (γS_fam s u) = γ s (t_fam s u) := by
      intro s hs
      by_cases hs0 : s = 0
      · subst hs0
        dsimp only [γS_fam, t_fam]; rw [if_pos rfl, if_pos rfl]
        exact ⟨ht0_0, ht0_mono, ht0_cont, fun u => hO_notB _ (hγ0_range ▸ ⟨t_of_u0 u, rfl⟩),
          fun T _ => ht0_inv T (fun r _ => hO_notB _ (hγ0_range ▸ ⟨r, rfl⟩)),
          hγS0_ic, hγS0_0.trans hσS0_eq.symm, hγS0_π⟩
      · dsimp only [γS_fam, t_fam]; rw [if_neg hs0, dif_pos hs, if_neg hs0, dif_pos hs]
        exact Classical.choose_spec (Classical.choose_spec (hlift_s s hs))
    -- Helper: continuity of `s ↦ ∫ r in 0..(Tfun s), (branchNorm (γ s r))⁻¹` whenever `Tfun` is continuous on `Ioo (-a) a` with `0 ≤ Tfun s ≤ 2 * τ 0 + 1`:
    have hint_cont_on : ∀ {a : ℝ} (ha : 0 < a) (ha_le : a ≤ δ_stay) (Tfun : ℝ → ℝ),
        ContinuousOn Tfun (Ioo (-a) a) → (∀ s ∈ Ioo (-a) a, Tfun s ∈ Icc (0 : ℝ) (2 * τ 0 + 1)) →
        ContinuousOn (fun s => ∫ r in (0 : ℝ)..(Tfun s), (branchNorm (γ s r))⁻¹) (Ioo (-a) a) := by
      intro a ha ha_le Tfun hTf_cont hTf_mem s₀ hs₀
      set δ₀ := min (a - |s₀|) (a / 2)
      have hδ₀_pos : 0 < δ₀ := lt_min (by have := abs_lt.mpr hs₀; linarith) (half_pos ha)
      have hsub_stay : Icc (s₀ - δ₀ / 2) (s₀ + δ₀ / 2) ⊆ Ioo (-δ_stay) δ_stay := by
        intro s hs
        have h1 : |s₀| + δ₀ ≤ a := by linarith [min_le_left (a - |s₀|) (a / 2)]
        have h2a := neg_abs_le s₀; have h2b := le_abs_self s₀
        constructor <;> linarith [hs.1, hs.2, ha_le]
      let g_inv : ℝ × ℝ → ℝ := fun p => (branchNorm (γ p.1 p.2))⁻¹
      have hg_cont : ContinuousOn g_inv (Icc (s₀ - δ₀ / 2) (s₀ + δ₀ / 2) ×ˢ Icc (0 : ℝ) (2 * τ 0 + 1)) := by
        refine (hbranchNorm_cont.comp_continuousOn (hγ_joint.mono ?_)).inv₀ ?_
        · intro p hp
          have hps := hsub_stay hp.1
          exact ⟨⟨lt_of_le_of_lt (neg_le_neg (le_trans hδstay_le (min_le_left _ _))) hps.1,
                  lt_of_lt_of_le hps.2 (le_trans hδstay_le (min_le_left _ _))⟩, hp.2.1⟩
        · intro p hp; exact ne_of_gt ((hbranchNorm_pos_iff _).mpr (hstay p.1 (hsub_stay hp.1) p.2 hp.2))
      have hcomp_box : IsCompact (Icc (s₀ - δ₀ / 2) (s₀ + δ₀ / 2) ×ˢ Icc (0 : ℝ) (2 * τ 0 + 1)) :=
        isCompact_Icc.prod isCompact_Icc
      obtain ⟨M_inv, hM_inv⟩ : ∃ M_inv > 0, ∀ p ∈ Icc (s₀ - δ₀ / 2) (s₀ + δ₀ / 2) ×ˢ Icc (0 : ℝ) (2 * τ 0 + 1),
          |g_inv p| ≤ M_inv := by
        obtain ⟨pmax, _, hpmax⟩ := hcomp_box.exists_isMaxOn
          ⟨(s₀, 0), ⟨⟨by linarith, by linarith⟩, ⟨le_rfl, by linarith⟩⟩⟩ hg_cont.abs
        exact ⟨|g_inv pmax| + 1, by positivity, fun p hp => by
          have hle : |g_inv p| ≤ |g_inv pmax| := hpmax hp
          linarith⟩
      have hunif := hcomp_box.uniformContinuousOn_of_continuous hg_cont
      rw [Metric.continuousWithinAt_iff]; intro ε hε
      obtain ⟨δu, hδu_pos, hδu⟩ := Metric.uniformContinuousOn_iff.mp hunif
        (ε / (2 * (2 * τ 0 + 2))) (div_pos hε (by linarith))
      obtain ⟨δT, hδT_pos, hδT⟩ := Metric.continuousWithinAt_iff.mp (hTf_cont s₀ hs₀)
        (ε / (2 * M_inv)) (div_pos hε (by linarith [hM_inv.1]))
      refine ⟨min (min (δ₀ / 2) δu) δT, lt_min (lt_min (half_pos hδ₀_pos) hδu_pos) hδT_pos, fun s hs hdist => ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      have hs_Icc : s ∈ Icc (s₀ - δ₀ / 2) (s₀ + δ₀ / 2) := by
        have h1 : |s - s₀| < δ₀ / 2 := lt_of_lt_of_le hdist (le_trans (min_le_left _ _) (min_le_left _ _))
        exact ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩
      have hs0_Icc : s₀ ∈ Icc (s₀ - δ₀ / 2) (s₀ + δ₀ / 2) := ⟨by linarith, by linarith⟩
      have hT_s := hTf_mem s hs; have hT_s0 := hTf_mem s₀ hs₀
      have hcs : ContinuousOn (fun r => g_inv (s, r)) (Icc 0 (2 * τ 0 + 1)) :=
        hg_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun r hr => ⟨hs_Icc, hr⟩)
      have hcs0 : ContinuousOn (fun r => g_inv (s₀, r)) (Icc 0 (2 * τ 0 + 1)) :=
        hg_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun r hr => ⟨hs0_Icc, hr⟩)
      have hsplit : (∫ r in (0 : ℝ)..(Tfun s), g_inv (s, r)) - (∫ r in (0 : ℝ)..(Tfun s₀), g_inv (s₀, r)) =
          ((∫ r in (0 : ℝ)..(Tfun s₀), g_inv (s, r)) - (∫ r in (0 : ℝ)..(Tfun s₀), g_inv (s₀, r))) +
          (∫ r in (Tfun s₀)..(Tfun s), g_inv (s, r)) := by
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          ((hcs.mono (Icc_subset_Icc_right hT_s0.2)).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hT_s0.1)
          ((hcs.mono (uIcc_subset_Icc hT_s0 hT_s)).intervalIntegrable (μ := MeasureTheory.volume))
        linarith
      change |(∫ r in (0 : ℝ)..(Tfun s), g_inv (s, r)) - (∫ r in (0 : ℝ)..(Tfun s₀), g_inv (s₀, r))| < ε
      rw [hsplit]
      have hpart1 : |(∫ r in (0 : ℝ)..(Tfun s₀), g_inv (s, r)) - (∫ r in (0 : ℝ)..(Tfun s₀), g_inv (s₀, r))| < ε / 2 := by
        rw [← intervalIntegral.integral_sub
          ((hcs.mono (Icc_subset_Icc_right hT_s0.2)).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hT_s0.1)
          ((hcs0.mono (Icc_subset_Icc_right hT_s0.2)).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hT_s0.1)]
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun r => g_inv (s, r) - g_inv (s₀, r)) (C := ε / (2 * (2 * τ 0 + 2)))
          (a := 0) (b := Tfun s₀)
          (fun r hr => le_of_lt (by
            have hr' : r ∈ Icc 0 (Tfun s₀) := by rw [← uIcc_of_le hT_s0.1]; exact uIoc_subset_uIcc hr
            have hdp : dist (s, r) (s₀, r) < δu := by
              rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_left (abs_nonneg _)]
              exact lt_of_lt_of_le hdist (le_trans (min_le_left _ _) (min_le_right _ _))
            simpa [Real.norm_eq_abs, Real.dist_eq] using hδu (s, r) ⟨hs_Icc, ⟨hr'.1, le_trans hr'.2 hT_s0.2⟩⟩
              (s₀, r) ⟨hs0_Icc, ⟨hr'.1, le_trans hr'.2 hT_s0.2⟩⟩ hdp))
        rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hT_s0.1, mul_comm] at hle
        have hlt : Tfun s₀ * (ε / (2 * (2 * τ 0 + 2))) < ε / 2 := by
          have hpos : 0 < 2 * (2 * τ 0 + 2) := by linarith
          calc Tfun s₀ * (ε / (2 * (2 * τ 0 + 2))) ≤ (2 * τ 0 + 1) * (ε / (2 * (2 * τ 0 + 2))) :=
                mul_le_mul_of_nonneg_right hT_s0.2 (by positivity)
            _ < (2 * τ 0 + 2) * (ε / (2 * (2 * τ 0 + 2))) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
            _ = ε / 2 := by field_simp [ne_of_gt (by linarith : 0 < 2 * τ 0 + 2)]
        exact lt_of_le_of_lt hle hlt
      have hpart2 : |∫ r in (Tfun s₀)..(Tfun s), g_inv (s, r)| < ε / 2 := by
        have hbd : |∫ r in (Tfun s₀)..(Tfun s), g_inv (s, r)| ≤ M_inv * |Tfun s - Tfun s₀| := by
          simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
            (f := fun r => g_inv (s, r)) (C := M_inv)
            (fun r hr => by
              rw [Real.norm_eq_abs]
              exact hM_inv.2 (s, r) ⟨hs_Icc, uIcc_subset_Icc hT_s0 hT_s (uIoc_subset_uIcc hr)⟩)
        have hTdist : |Tfun s - Tfun s₀| < ε / (2 * M_inv) := by
          simpa [Real.dist_eq] using hδT hs (lt_of_lt_of_le hdist (min_le_right _ _))
        have hmul : M_inv * |Tfun s - Tfun s₀| < M_inv * (ε / (2 * M_inv)) :=
          mul_lt_mul_of_pos_left hTdist hM_inv.1
        have heq : M_inv * (ε / (2 * M_inv)) = ε / 2 := by field_simp [ne_of_gt hM_inv.1]
        linarith
      calc |(∫ r in (0 : ℝ)..(Tfun s₀), g_inv (s, r)) - (∫ r in (0 : ℝ)..(Tfun s₀), g_inv (s₀, r)) +
              ∫ r in (Tfun s₀)..(Tfun s), g_inv (s, r)|
          ≤ |(∫ r in (0 : ℝ)..(Tfun s₀), g_inv (s, r)) - (∫ r in (0 : ℝ)..(Tfun s₀), g_inv (s₀, r))| +
              |∫ r in (Tfun s₀)..(Tfun s), g_inv (s, r)| := abs_add_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add hpart1 hpart2
        _ = ε := add_halves ε
    -- Covering-sheet stability on `[0, T_target]` (`T_target ≤ 2 * τ 0`):
    -- For `η s t := γS_fam s (∫ r in 0..t, (branchNorm (γ s r))⁻¹)` (`π (η s t) = γ s t`),
    -- if `η 0 T_target ∈ W_end` (open) and `Tfun s → T_target`, then `η s (Tfun s) ∈ W_end` for small `s`!
    let η : ℝ → ℝ → S.carrier := fun s t => γS_fam s (∫ r in (0 : ℝ)..t, (branchNorm (γ s r))⁻¹)
    have hη_cont_t : ∀ s ∈ Ioo (-δ_stay) δ_stay, ContinuousOn (η s) (Icc 0 (2 * τ 0 + 1)) := by
      intro s hs
      have hspec := hfam_spec s hs
      have hcont_g : ContinuousOn (fun r => (branchNorm (γ s r))⁻¹) (Icc 0 (2 * τ 0 + 1)) :=
        (hbranchNorm_cont.comp (hγ_props s ⟨lt_of_le_of_lt (neg_le_neg (le_trans hδstay_le (min_le_left _ _))) hs.1,
          lt_of_lt_of_le hs.2 (le_trans hδstay_le (min_le_left _ _))⟩).1.1).continuousOn.inv₀
          (fun r hr => ne_of_gt ((hbranchNorm_pos_iff _).mpr (hstay s hs r hr)))
      have hint_c : ContinuousOn (fun t => ∫ r in (0 : ℝ)..t, (branchNorm (γ s r))⁻¹) (Icc 0 (2 * τ 0 + 1)) := by
        intro t ht
        have h1 : IntervalIntegrable (fun r => (branchNorm (γ s r))⁻¹) MeasureTheory.volume 0 (2 * τ 0 + 1) :=
          hcont_g.intervalIntegrable_of_Icc (by linarith)
        have hc := intervalIntegral.continuousOn_primitive_interval' h1 left_mem_uIcc
        rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ 2 * τ 0 + 1)] at hc
        exact hc t ht
      exact hspec.2.2.2.2.2.1.1.comp_continuousOn hint_c
    have hη_π : ∀ s ∈ Ioo (-δ_stay) δ_stay, ∀ t ∈ Icc (0 : ℝ) (2 * τ 0 + 1), π (η s t) = γ s t := by
      intro s hs t ht
      have hspec := hfam_spec s hs
      dsimp only [η]
      rw [hspec.2.2.2.2.2.2.2, hspec.2.2.2.2.1 t (fun r hr => hstay s hs r (by rw [uIcc_of_le ht.1] at hr; exact ⟨hr.1, le_trans hr.2 ht.2⟩))]
    have hη_0 : ∀ s ∈ Ioo (-δ_stay) δ_stay, η s 0 = S.invFun i₀ (σ_S s) := fun s hs => by
      dsimp only [η]; rw [intervalIntegral.integral_same]; exact (hfam_spec s hs).2.2.2.2.2.2.1
    -- Covering-sheet stability via finite grid subdivision on `[0, T_target]`:
    have hsheet_cont : ∀ (T_target : ℝ), T_target ∈ Icc (0 : ℝ) (2 * τ 0) →
        ∀ (W_end : Set S.carrier), IsOpen W_end → η 0 T_target ∈ W_end →
        ∃ δ_e > 0, δ_e ≤ δ_stay ∧ ∀ s ∈ Ioo (-δ_e) δ_e, ∀ t ∈ Icc (0 : ℝ) (2 * τ 0 + 1),
          |t - T_target| < δ_e → η s t ∈ W_end := by
      intro T_target hT_mem W_end hWend_open hWend_mem
      -- For every `t ∈ [0, T_target]`, get a trivializing neighborhood `W_t` of `η 0 t`:
      have htriv_t : ∀ t ∈ Icc (0 : ℝ) T_target,
          ∃ (Wt : Set S.carrier) (st : T2.carrier → S.carrier),
            IsOpen Wt ∧ η 0 t ∈ Wt ∧ Disjoint Wt (ι '' Wt) ∧ IsOpen (π '' Wt) ∧
            ContinuousOn st (π '' Wt) ∧ (∀ y ∈ π '' Wt, st y ∈ Wt ∧ π (st y) = y) ∧
            (∀ q ∈ Wt, st (π q) = q) := by
        intro t ht
        have hnotB : π (η 0 t) ∉ B := by
          rw [hη_π 0 ⟨neg_lt_zero.mpr hδstay_pos, hδstay_pos⟩ t ⟨ht.1, by linarith [ht.2, hT_mem.2]⟩]
          exact hO_notB _ (hγ0_range ▸ ⟨t, rfl⟩)
        obtain ⟨W, sec', _, _, h1, h2, _, h3, h4, _, _, h5, h6, h7, _⟩ := hlocal_sec (η 0 t) hnotB
        exact ⟨W, sec', h1, h2, h3, h4, h5, h6, h7⟩
      -- By compactness of `[0, T_target]` + Lebesgue number lemma, pick `M : ℕ` (`M ≥ 1`) so every subinterval `[k*T/M, (k+1)*T/M]` maps into a single `Wt`:
      have hcov_grid : ∃ (M : ℕ) (Ws : Fin (M + 1) → Set S.carrier) (secs : Fin (M + 1) → T2.carrier → S.carrier),
          (∀ k : Fin (M + 1), IsOpen (Ws k) ∧ Disjoint (Ws k) (ι '' Ws k) ∧ IsOpen (π '' Ws k) ∧
            ContinuousOn (secs k) (π '' Ws k) ∧ (∀ y ∈ π '' Ws k, secs k y ∈ Ws k ∧ π (secs k y) = y) ∧
            (∀ q ∈ Ws k, secs k (π q) = q)) ∧
          (∀ k : Fin (M + 1), ∀ t ∈ Icc ((k.1 : ℝ) * T_target / (M + 1 : ℕ)) (((k.1 + 1 : ℕ) : ℝ) * T_target / (M + 1 : ℕ)),
            η 0 t ∈ Ws k) := by
        have hopen_pre : ∀ t (ht : t ∈ Icc (0 : ℝ) T_target),
            ∃ r > 0, ∀ t' ∈ Icc (0 : ℝ) T_target, |t' - t| < r → η 0 t' ∈ Classical.choose (htriv_t t ht) := by
          intro t ht
          have hspec := Classical.choose_spec (htriv_t t ht)
          have hW_open := (Classical.choose_spec hspec).1
          have hW_mem := (Classical.choose_spec hspec).2.1
          have hc := (hη_cont_t 0 ⟨neg_lt_zero.mpr hδstay_pos, hδstay_pos⟩).mono
            (Icc_subset_Icc_right (by linarith [hT_mem.2])) t ht
          obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhdsWithin_iff.mp (hc.preimage_mem_nhdsWithin (hW_open.mem_nhds hW_mem))
          exact ⟨r, hr_pos, fun t' ht' hdt => hr ⟨by simpa [Metric.mem_ball, Real.dist_eq] using hdt, ht'⟩⟩
        let Ucov : ℝ → Set ℝ := fun t => if h : t ∈ Icc (0 : ℝ) T_target then Metric.ball t ((Classical.choose (hopen_pre t h)) / 2) else ∅
        obtain ⟨Fset, hFsub, hFfin, hFcov⟩ := isCompact_Icc.elim_finite_subcover_image
          (s := Icc (0 : ℝ) T_target) (c := Ucov)
          (fun t ht => by dsimp only [Ucov]; rw [dif_pos ht]; exact Metric.isOpen_ball)
          (fun t ht => Set.mem_biUnion ht (by dsimp only [Ucov]; rw [dif_pos ht]; exact Metric.mem_ball_self (half_pos (Classical.choose_spec (hopen_pre t ht)).1)))
        let Ffin := hFfin.toFinset
        set rmin : ℝ := Ffin.inf' (by
          by_contra hemp
          obtain ⟨t₀, ht₀F, _⟩ := Set.mem_iUnion₂.mp (hFcov (⟨le_rfl, hT_mem.1⟩ : (0 : ℝ) ∈ Icc 0 T_target))
          exact Finset.notMem_empty t₀ ((Finset.not_nonempty_iff_eq_empty.mp hemp) ▸ (hFfin.mem_toFinset.mpr ht₀F)))
          fun t => if h : t ∈ Icc (0 : ℝ) T_target then (Classical.choose (hopen_pre t h)) / 2 else 1
        have hrmin_pos : 0 < rmin := by
          rw [Finset.lt_inf'_iff]; intro t ht
          have hti := hFsub (hFfin.mem_toFinset.mp ht)
          rw [dif_pos hti]; exact half_pos (Classical.choose_spec (hopen_pre t hti)).1
        obtain ⟨M, hM⟩ := exists_nat_gt (T_target / rmin)
        have hstep_lt : T_target / ((M + 1 : ℕ) : ℝ) < rmin := by
          have hM1 : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos M)
          rw [div_lt_iff₀ hM1]
          have h1 : T_target / rmin < ((M + 1 : ℕ) : ℝ) := lt_trans hM (by exact_mod_cast Nat.lt_succ_self M)
          have h2 := (div_lt_iff₀ hrmin_pos).mp h1; linarith
        have hpick : ∀ k : Fin (M + 1), ∃ t₀, ∃ (ht₀ : t₀ ∈ Icc (0 : ℝ) T_target),
            ∀ t ∈ Icc ((k.1 : ℝ) * T_target / (M + 1 : ℕ)) (((k.1 + 1 : ℕ) : ℝ) * T_target / (M + 1 : ℕ)),
              η 0 t ∈ Classical.choose (htriv_t t₀ ht₀) := by
          intro k
          have hM1 : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos M)
          set tk : ℝ := (k.1 : ℝ) * T_target / ((M + 1 : ℕ) : ℝ)
          have htk_mem : tk ∈ Icc (0 : ℝ) T_target := by
            refine ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg k.1) hT_mem.1) (le_of_lt hM1), ?_⟩
            rw [div_le_iff₀ hM1]
            have hk_le : (k.1 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast le_of_lt k.2
            nlinarith [hT_mem.1]
          obtain ⟨t₀, ht₀F, htk_ball⟩ := Set.mem_iUnion₂.mp (hFcov htk_mem)
          have ht₀I := hFsub ht₀F
          dsimp only [Ucov] at htk_ball; rw [dif_pos ht₀I] at htk_ball
          refine ⟨t₀, ht₀I, fun t ht => ?_⟩
          have ht_Icc : t ∈ Icc (0 : ℝ) T_target := by
            refine ⟨le_trans htk_mem.1 ht.1, ?_⟩
            have hle : (((k.1 + 1 : ℕ) : ℝ) * T_target / ((M + 1 : ℕ) : ℝ)) ≤ T_target := by
              rw [div_le_iff₀ hM1]
              have hk1 : ((k.1 + 1 : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast k.2
              nlinarith [hT_mem.1]
            exact le_trans ht.2 hle
          have hdiff : |t - tk| ≤ T_target / ((M + 1 : ℕ) : ℝ) := by
            rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
            have : (((k.1 + 1 : ℕ) : ℝ) * T_target / ((M + 1 : ℕ) : ℝ)) - tk = T_target / ((M + 1 : ℕ) : ℝ) := by
              dsimp only [tk]; push_cast; ring
            linarith [ht.2]
          have hr_le : rmin ≤ (Classical.choose (hopen_pre t₀ ht₀I)) / 2 := by
            have := Finset.inf'_le (f := fun t => if h : t ∈ Icc (0 : ℝ) T_target then (Classical.choose (hopen_pre t h)) / 2 else 1) (hFfin.mem_toFinset.mpr ht₀F)
            rwa [dif_pos ht₀I] at this
          have hdt : |t - t₀| < Classical.choose (hopen_pre t₀ ht₀I) := by
            rw [Metric.mem_ball, Real.dist_eq] at htk_ball
            calc |t - t₀| = |(t - tk) + (tk - t₀)| := by ring_nf
              _ ≤ |t - tk| + |tk - t₀| := abs_add_le _ _
              _ < rmin + (Classical.choose (hopen_pre t₀ ht₀I)) / 2 := add_lt_add (lt_of_le_of_lt hdiff hstep_lt) htk_ball
              _ ≤ Classical.choose (hopen_pre t₀ ht₀I) := by linarith
          exact (Classical.choose_spec (hopen_pre t₀ ht₀I)).2 t ht_Icc hdt
        refine ⟨M, fun k => Classical.choose (htriv_t (Classical.choose (hpick k)) (Classical.choose_spec (hpick k)).1),
          fun k => Classical.choose (Classical.choose_spec (htriv_t (Classical.choose (hpick k)) (Classical.choose_spec (hpick k)).1)),
          fun k => ?_, fun k => (Classical.choose_spec (hpick k)).2⟩
        have hs := Classical.choose_spec (Classical.choose_spec (htriv_t (Classical.choose (hpick k)) (Classical.choose_spec (hpick k)).1))
        exact ⟨hs.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2⟩
      obtain ⟨M, Ws, secs, hWs, hWs_cov⟩ := hcov_grid
      -- Also pick a trivializing `W_last ⊆ W_end` around `η 0 T_target`:
      have hnotB_end : π (η 0 T_target) ∉ B := by
        rw [hη_π 0 ⟨neg_lt_zero.mpr hδstay_pos, hδstay_pos⟩ T_target ⟨hT_mem.1, by linarith [hT_mem.2]⟩]
        exact hO_notB _ (hγ0_range ▸ ⟨T_target, rfl⟩)
      obtain ⟨W_last0, sec_last, _, _, hWl_open, hWl_mem, _, hWl_disj, hπWl_open, _, _, hsec_last_c, hsec_last_m, hsec_last_l, _⟩ :=
        hlocal_sec (η 0 T_target) hnotB_end
      let W_last : Set S.carrier := W_last0 ∩ W_end
      have hWlast_open : IsOpen W_last := hWl_open.inter hWend_open
      have hWlast_mem : η 0 T_target ∈ W_last := ⟨hWl_mem, hWend_mem⟩
      -- Helper: for any compact `[a, b] ⊆ [0, 2 * τ 0 + 1]` and open `V ⊆ T2` containing `γ 0 '' [a, b]`,
      -- there exists `δ_v > 0` such that `∀ s ∈ Ioo (-δ_v) δ_v, ∀ t ∈ [a, b], γ s t ∈ V`:
      have htube_V : ∀ (a b : ℝ) (hab : a ≤ b) (hb : b ≤ 2 * τ 0 + 1) (ha0 : 0 ≤ a) (V : Set T2.carrier),
          IsOpen V → (∀ t ∈ Icc a b, γ 0 t ∈ V) →
          ∃ δ_v > 0, δ_v ≤ δ_stay ∧ ∀ s ∈ Ioo (-δ_v) δ_v, ∀ t ∈ Icc a b, γ s t ∈ V := by
        intro a b hab hb ha0 V hV_open hV_cov
        have hpt : ∀ t ∈ Icc a b, ∃ ε > 0, ∀ s ∈ Metric.ball (0 : ℝ) ε, ∀ t' ∈ Metric.ball t ε,
            s ∈ Ioo (-δ_stay) δ_stay → 0 ≤ t' → γ s t' ∈ V := by
          intro t ht
          have hc := hγ_joint (0, t) ⟨⟨neg_lt_zero.mpr hδ'_pos, hδ'_pos⟩, le_trans ha0 ht.1⟩
          have hpre := hc.preimage_mem_nhdsWithin (hV_open.mem_nhds (hV_cov t ht))
          rw [nhdsWithin_prod_eq] at hpre
          obtain ⟨Us, hUs, Ut, hUt, hsub⟩ := Filter.mem_prod_iff.mp hpre
          rw [nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hδ'_pos, hδ'_pos⟩)] at hUs
          obtain ⟨ε₁, hε₁_pos, hε₁⟩ := Metric.mem_nhds_iff.mp hUs
          obtain ⟨ε₂, hε₂_pos, hε₂⟩ := Metric.mem_nhdsWithin_iff.mp hUt
          exact ⟨min ε₁ ε₂, lt_min hε₁_pos hε₂_pos, fun s hs t' ht' _ ht'0 =>
            hsub (a := (s, t')) ⟨hε₁ (Metric.ball_subset_ball (min_le_left _ _) hs),
              hε₂ ⟨Metric.ball_subset_ball (min_le_right _ _) ht', ht'0⟩⟩⟩
        let Ucov : ℝ → Set ℝ := fun t => if h : t ∈ Icc a b then Metric.ball t (Classical.choose (hpt t h)) else ∅
        obtain ⟨Fset, hFsub, hFfin, hFcov⟩ := isCompact_Icc.elim_finite_subcover_image
          (s := Icc a b) (c := Ucov)
          (fun t ht => by dsimp only [Ucov]; rw [dif_pos ht]; exact Metric.isOpen_ball)
          (fun t ht => Set.mem_biUnion ht (by dsimp only [Ucov]; rw [dif_pos ht]; exact Metric.mem_ball_self (Classical.choose_spec (hpt t ht)).1))
        let Ffin := hFfin.toFinset
        set δ_v : ℝ := min δ_stay (Ffin.inf' (by
          by_contra hemp
          obtain ⟨t₀, ht₀F, _⟩ := Set.mem_iUnion₂.mp (hFcov (⟨le_rfl, hab⟩ : a ∈ Icc a b))
          exact Finset.notMem_empty t₀ ((Finset.not_nonempty_iff_eq_empty.mp hemp) ▸ (hFfin.mem_toFinset.mpr ht₀F)))
          fun t => if h : t ∈ Icc a b then Classical.choose (hpt t h) else 1)
        have hδv_pos : 0 < δ_v := lt_min hδstay_pos (by
          rw [Finset.lt_inf'_iff]; intro t ht
          have hti := hFsub (hFfin.mem_toFinset.mp ht)
          rw [dif_pos hti]; exact (Classical.choose_spec (hpt t hti)).1)
        refine ⟨δ_v, hδv_pos, min_le_left _ _, fun s hs t ht => ?_⟩
        obtain ⟨t₀, ht₀F, htt₀⟩ := Set.mem_iUnion₂.mp (hFcov ht)
        have ht₀I := hFsub ht₀F; dsimp only [Ucov] at htt₀; rw [dif_pos ht₀I] at htt₀
        have hle_t₀ : δ_v ≤ Classical.choose (hpt t₀ ht₀I) := by
          calc δ_v ≤ Ffin.inf' _ _ := min_le_right _ _
            _ ≤ _ := Finset.inf'_le _ (hFfin.mem_toFinset.mpr ht₀F)
            _ = _ := dif_pos ht₀I
        have hs_b : s ∈ Metric.ball (0 : ℝ) (Classical.choose (hpt t₀ ht₀I)) := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have hs_st : s ∈ Ioo (-δ_stay) δ_stay := ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
        exact (Classical.choose_spec (hpt t₀ ht₀I)).2 s hs_b t htt₀ hs_st (le_trans ha0 ht.1)
      -- Helper: if `η s a ∈ W`, `W` is open & disjoint from `ι '' W`, and `π (η s t) ∈ π '' W` on `[a, b]`,
      -- then `η s t ∈ W` for ALL `t ∈ [a, b]`!
      have hstay_sheet : ∀ {s a b : ℝ} (hs : s ∈ Ioo (-δ_stay) δ_stay) (ha0 : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * τ 0 + 1)
          {W : Set S.carrier}, IsOpen W → Disjoint W (ι '' W) → η s a ∈ W →
          (∀ t ∈ Icc a b, γ s t ∈ π '' W) → ∀ t ∈ Icc a b, η s t ∈ W := by
        intro s a b hs ha0 hab hb W hW_open hW_disj hηa hπ_in t ht
        have hιW_open : IsOpen (ι '' W) := by
          have heq : ι '' W = ι ⁻¹' W := by
            ext q; simp only [mem_image, mem_preimage]
            exact ⟨fun ⟨r, hr, hreq⟩ => by rw [← hreq, hι_inv]; exact hr, fun hq => ⟨ι q, hq, hι_inv q⟩⟩
          rw [heq]; exact hW_open.preimage hι_cont
        have hsub_u : η s '' Icc a b ⊆ W ∪ ι '' W := by
          rintro _ ⟨r, hr, rfl⟩
          obtain ⟨w, hwW, hπw⟩ := hπ_in r hr
          have hπeq : π (η s r) = π w := by rw [hη_π s hs r ⟨le_trans ha0 hr.1, le_trans hr.2 hb⟩, hπw]
          rcases (hπ_fib (η s r) w).mp hπeq with heq | hιeq
          · exact Or.inl (heq ▸ hwW)
          · exact Or.inr ⟨w, hwW, hιeq.symm⟩
        by_contra hnotW
        have hι_t : η s t ∈ ι '' W := (hsub_u ⟨t, ht, rfl⟩).resolve_left hnotW
        have hconn : IsPreconnected (η s '' Icc a b) :=
          isPreconnected_Icc.image (η s) ((hη_cont_t s hs).mono (Icc_subset_Icc ha0 hb))
        obtain ⟨q, _, hqW, hqιW⟩ := hconn W (ι '' W) hW_open hιW_open hsub_u
          ⟨η s a, ⟨a, ⟨le_rfl, hab⟩, rfl⟩, hηa⟩ ⟨η s t, ⟨t, ht, rfl⟩, hι_t⟩
        exact Set.disjoint_left.mp hW_disj hqW hqιW
      -- By induction on `k ≤ M + 1`, `s ↦ η s (k * T_target / (M + 1))` is continuous at `0`!
      have hind : ∀ k : ℕ, k ≤ M + 1 →
          ∀ V : Set S.carrier, IsOpen V → η 0 ((k : ℝ) * T_target / ((M + 1 : ℕ) : ℝ)) ∈ V →
            ∃ δ_k > 0, δ_k ≤ δ_stay ∧ ∀ s ∈ Ioo (-δ_k) δ_k, η s ((k : ℝ) * T_target / ((M + 1 : ℕ) : ℝ)) ∈ V := by
        intro k
        induction k with
        | zero =>
          intro _ V hV_open hV_mem
          simp only [Nat.cast_zero, zero_mul, zero_div] at hV_mem ⊢
          have hcont0 : ContinuousWithinAt (fun s => S.invFun i₀ (σ_S s)) (Ioo (-δ_stay) δ_stay) 0 := by
            have h1 : ContinuousOn (fun s => S.invFun i₀ (σ_S s)) (Ioo (-δ_stay) δ_stay) :=
              (S.invFun_cont i₀).comp
                ((fun s hs => (hσS_an s ⟨lt_of_le_of_lt (neg_le_neg (le_trans hδstay_le (min_le_right _ _))) hs.1,
                  lt_of_lt_of_le hs.2 (le_trans hδstay_le (min_le_right _ _))⟩).continuousAt.continuousWithinAt))
                (fun s hs => hσS_tgt s ⟨lt_of_le_of_lt (neg_le_neg (le_trans hδstay_le (min_le_right _ _))) hs.1,
                  lt_of_lt_of_le hs.2 (le_trans hδstay_le (min_le_right _ _))⟩)
            exact h1 0 ⟨neg_lt_zero.mpr hδstay_pos, hδstay_pos⟩
          have hnhds := hcont0.preimage_mem_nhdsWithin (hV_open.mem_nhds (by rw [← hη_0 0 ⟨neg_lt_zero.mpr hδstay_pos, hδstay_pos⟩]; exact hV_mem))
          rw [nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hδstay_pos, hδstay_pos⟩)] at hnhds
          obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.mem_nhds_iff.mp hnhds
          refine ⟨min δ₀ δ_stay, lt_min hδ₀_pos hδstay_pos, min_le_right _ _, fun s hs => ?_⟩
          rw [hη_0 s ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩]
          exact hδ₀ (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩)
        | succ k ih =>
          intro hk V hV_open hV_mem
          have hk_lt : k < M + 1 := Nat.lt_of_succ_le hk
          let kf : Fin (M + 1) := ⟨k, hk_lt⟩
          have hM1 : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos M)
          set a := (k : ℝ) * T_target / ((M + 1 : ℕ) : ℝ)
          set b := ((k + 1 : ℕ) : ℝ) * T_target / ((M + 1 : ℕ) : ℝ)
          have ha0 : 0 ≤ a := div_nonneg (mul_nonneg (Nat.cast_nonneg k) hT_mem.1) (le_of_lt hM1)
          have hab : a ≤ b := by
            dsimp only [a, b]; apply div_le_div_of_nonneg_right _ (le_of_lt hM1)
            have : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
            nlinarith [hT_mem.1]
          have hb_le : b ≤ 2 * τ 0 + 1 := by
            have hbT : b ≤ T_target := by
              dsimp only [b]; rw [div_le_iff₀ hM1]
              have : ((k + 1 : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast hk
              nlinarith [hT_mem.1]
            linarith [hT_mem.2]
          have hηa_W : η 0 a ∈ Ws kf := hWs_cov kf a ⟨le_rfl, hab⟩
          have hηb_W : η 0 b ∈ Ws kf := hWs_cov kf b ⟨hab, le_rfl⟩
          -- Step 1: `η s a ∈ Ws kf` for `|s| < δ₁` (by IH):
          obtain ⟨δ₁, hδ1_pos, hδ1_le, hδ1⟩ := ih (Nat.le_of_succ_le hk) (Ws kf) (hWs kf).1 hηa_W
          -- Step 2: `γ s t ∈ π '' Ws kf` for `|s| < δ₂` and `t ∈ [a, b]` (by `htube_V`):
          obtain ⟨δ₂, hδ2_pos, hδ2_le, hδ2⟩ := htube_V a b hab hb_le ha0 (π '' Ws kf) (hWs kf).2.2.1
            (fun t ht => ⟨η 0 t, hWs_cov kf t ht, hη_π 0 ⟨neg_lt_zero.mpr hδstay_pos, hδstay_pos⟩ t ⟨le_trans ha0 ht.1, le_trans ht.2 hb_le⟩⟩)
          -- Step 3: `secs kf (γ s b) ∈ V` for `|s| < δ₃` (since `secs kf` is continuous at `γ 0 b` and `secs kf (γ 0 b) = η 0 b ∈ V`):
          have hγ0b_in : γ 0 b ∈ π '' Ws kf := ⟨η 0 b, hηb_W, hη_π 0 ⟨neg_lt_zero.mpr hδstay_pos, hδstay_pos⟩ b ⟨le_trans ha0 hab, hb_le⟩⟩
          have hsec_b_eq : secs kf (γ 0 b) = η 0 b := by
            rw [← hη_π 0 ⟨neg_lt_zero.mpr hδstay_pos, hδstay_pos⟩ b ⟨le_trans ha0 hab, hb_le⟩]
            exact (hWs kf).2.2.2.2.2 (η 0 b) hηb_W
          have hcont_b : ContinuousWithinAt (fun s => secs kf (γ s b)) (Ioo (-δ₂) δ₂) 0 := by
            have hγb_c : ContinuousWithinAt (fun s => γ s b) (Ioo (-δ₂) δ₂) 0 := by
              have hc := hγ_joint (0, b) ⟨⟨neg_lt_zero.mpr hδ'_pos, hδ'_pos⟩, le_trans ha0 hab⟩
              have hmaps : MapsTo (fun s : ℝ => (s, b)) (Ioo (-δ₂) δ₂) (Ioo (-δ') δ' ×ˢ Ici (0 : ℝ)) :=
                fun s hs => ⟨⟨lt_of_le_of_lt (neg_le_neg (le_trans hδ2_le (le_trans hδstay_le (min_le_left _ _)))) hs.1,
                  lt_of_lt_of_le hs.2 (le_trans hδ2_le (le_trans hδstay_le (min_le_left _ _)))⟩, le_trans ha0 hab⟩
              exact ContinuousWithinAt.comp (g := fun p : ℝ × ℝ => γ p.1 p.2) (f := fun s : ℝ => (s, b))
                hc (continuous_id.prodMk continuous_const).continuousWithinAt hmaps
            exact ContinuousAt.comp_continuousWithinAt (g := secs kf) (f := fun s => γ s b)
              ((hWs kf).2.2.2.1.continuousAt ((hWs kf).2.2.1.mem_nhds hγ0b_in)) hγb_c
          have hnhds3 := hcont_b.preimage_mem_nhdsWithin (hV_open.mem_nhds (hsec_b_eq.symm ▸ hV_mem))
          rw [nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hδ2_pos, hδ2_pos⟩)] at hnhds3
          obtain ⟨δ₃, hδ3_pos, hδ3⟩ := Metric.mem_nhds_iff.mp hnhds3
          refine ⟨min (min δ₁ δ₂) δ₃, lt_min (lt_min hδ1_pos hδ2_pos) hδ3_pos,
            le_trans (min_le_left _ _) (le_trans (min_le_left _ _) hδ1_le), fun s hs => ?_⟩
          have hs1 : s ∈ Ioo (-δ₁) δ₁ := ⟨lt_of_le_of_lt (neg_le_neg (le_trans (min_le_left _ _) (min_le_left _ _))) hs.1,
            lt_of_lt_of_le hs.2 (le_trans (min_le_left _ _) (min_le_left _ _))⟩
          have hs2 : s ∈ Ioo (-δ₂) δ₂ := ⟨lt_of_le_of_lt (neg_le_neg (le_trans (min_le_left _ _) (min_le_right _ _))) hs.1,
            lt_of_lt_of_le hs.2 (le_trans (min_le_left _ _) (min_le_right _ _))⟩
          have hs_st : s ∈ Ioo (-δ_stay) δ_stay := ⟨lt_of_le_of_lt (neg_le_neg hδ1_le) hs1.1, lt_of_lt_of_le hs1.2 hδ1_le⟩
          have hηb_inW : η s b ∈ Ws kf :=
            hstay_sheet hs_st ha0 hab hb_le (hWs kf).1 (hWs kf).2.1 (hδ1 s hs1) (hδ2 s hs2) b ⟨hab, le_rfl⟩
          have hηb_eq : η s b = secs kf (γ s b) := by
            rw [← hη_π s hs_st b ⟨le_trans ha0 hab, hb_le⟩]
            exact ((hWs kf).2.2.2.2.2 (η s b) hηb_inW).symm
          rw [hηb_eq]
          exact hδ3 (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩)
      -- At `k = M + 1`, `((M + 1 : ℕ) : ℝ) * T_target / ((M + 1 : ℕ) : ℝ) = T_target`!
      have hM1_eq : ((M + 1 : ℕ) : ℝ) * T_target / ((M + 1 : ℕ) : ℝ) = T_target :=
        mul_div_cancel_left₀ T_target (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M))
      obtain ⟨δ_end1, hδe1_pos, hδe1_le, hδe1⟩ :=
        hind (M + 1) le_rfl W_last hWlast_open (by rw [hM1_eq]; exact hWlast_mem)
      -- Now also for `t` close to `T_target`, `γ s t ∈ π '' W_last0` and `sec_last (γ s t) ∈ W_end`!
      have hγ0T_in : γ 0 T_target ∈ π '' W_last0 :=
        ⟨η 0 T_target, hWl_mem, hη_π 0 ⟨neg_lt_zero.mpr hδstay_pos, hδstay_pos⟩ T_target ⟨hT_mem.1, by linarith [hT_mem.2]⟩⟩
      have hpre_last : {p : ℝ × ℝ | γ p.1 p.2 ∈ π '' W_last0 ∧ sec_last (γ p.1 p.2) ∈ W_end} ∈
          𝓝[Ioo (-δ') δ' ×ˢ Ici (0 : ℝ)] (0, T_target) := by
        have hc := hγ_joint (0, T_target) ⟨⟨neg_lt_zero.mpr hδ'_pos, hδ'_pos⟩, hT_mem.1⟩
        have hopen_V : IsOpen ((π '' W_last0) ∩ sec_last ⁻¹' W_end) :=
          hsec_last_c.isOpen_inter_preimage hπWl_open hWend_open
        have hmem_V : γ 0 T_target ∈ (π '' W_last0) ∩ sec_last ⁻¹' W_end := by
          refine ⟨hγ0T_in, ?_⟩
          rw [mem_preimage, ← hη_π 0 ⟨neg_lt_zero.mpr hδstay_pos, hδstay_pos⟩ T_target ⟨hT_mem.1, by linarith [hT_mem.2]⟩,
            hsec_last_l (η 0 T_target) hWl_mem]
          exact hWend_mem
        exact hc.preimage_mem_nhdsWithin (hopen_V.mem_nhds hmem_V)
      rw [nhdsWithin_prod_eq] at hpre_last
      obtain ⟨Us, hUs, Ut, hUt, hsub_last⟩ := Filter.mem_prod_iff.mp hpre_last
      rw [nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hδ'_pos, hδ'_pos⟩)] at hUs
      obtain ⟨ε₁, hε₁_pos, hε₁⟩ := Metric.mem_nhds_iff.mp hUs
      obtain ⟨ε₂, hε₂_pos, hε₂⟩ := Metric.mem_nhdsWithin_iff.mp hUt
      set δ_e : ℝ := min (min δ_end1 ε₁) ε₂
      have hδe_pos : 0 < δ_e := lt_min (lt_min hδe1_pos hε₁_pos) hε₂_pos
      refine ⟨δ_e, hδe_pos, le_trans (min_le_left _ _) (le_trans (min_le_left _ _) hδe1_le), fun s hs t ht hdt => ?_⟩
      have hs1 : s ∈ Ioo (-δ_end1) δ_end1 := ⟨lt_of_le_of_lt (neg_le_neg (le_trans (min_le_left _ _) (min_le_left _ _))) hs.1,
        lt_of_lt_of_le hs.2 (le_trans (min_le_left _ _) (min_le_left _ _))⟩
      have hs_st : s ∈ Ioo (-δ_stay) δ_stay := ⟨lt_of_le_of_lt (neg_le_neg hδe1_le) hs1.1, lt_of_lt_of_le hs1.2 hδe1_le⟩
      have hηT_Wl : η s T_target ∈ W_last0 := by
        have h := hδe1 s hs1; rw [hM1_eq] at h; exact h.1
      have hπ_in_sub : ∀ r ∈ uIcc T_target t, γ s r ∈ π '' W_last0 ∧ sec_last (γ s r) ∈ W_end := by
        intro r hr
        have hdr : |r - T_target| < ε₂ := by
          have hle : |r - T_target| ≤ |t - T_target| := by
            rw [mem_uIcc] at hr
            rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (by linarith)]; linarith
            · rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (by linarith)]; linarith
          exact lt_of_le_of_lt hle (lt_of_lt_of_le hdt (min_le_right _ _))
        have hr0 : 0 ≤ r := (uIcc_subset_Icc ⟨hT_mem.1, by linarith [hT_mem.2]⟩ ht hr).1
        exact hsub_last (a := (s, r)) ⟨hε₁ (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact
          ⟨lt_of_le_of_lt (neg_le_neg (le_trans (min_le_left _ _) (min_le_right _ _))) hs.1,
           lt_of_lt_of_le hs.2 (le_trans (min_le_left _ _) (min_le_right _ _))⟩),
          hε₂ ⟨by simpa [Metric.mem_ball, Real.dist_eq] using hdr, hr0⟩⟩
      -- Stay in `W_last0` on `uIcc T_target t` (connected!), hence `η s t = sec_last (γ s t) ∈ W_end`:
      have hηt_Wl : η s t ∈ W_last0 := by
        rcases le_total T_target t with hle | hge
        · exact hstay_sheet hs_st hT_mem.1 hle ht.2 hWl_open hWl_disj hηT_Wl
            (fun r hr => (hπ_in_sub r (by rwa [uIcc_of_le hle])).1) t ⟨hle, le_rfl⟩
        · -- Symmetric on `[t, T_target]`:
          have hιW_open : IsOpen (ι '' W_last0) := by
            have heq : ι '' W_last0 = ι ⁻¹' W_last0 := by
              ext q; simp only [mem_image, mem_preimage]
              exact ⟨fun ⟨r, hr, hreq⟩ => by rw [← hreq, hι_inv]; exact hr, fun hq => ⟨ι q, hq, hι_inv q⟩⟩
            rw [heq]; exact hWl_open.preimage hι_cont
          have hsub_u : η s '' Icc t T_target ⊆ W_last0 ∪ ι '' W_last0 := by
            rintro _ ⟨r, hr, rfl⟩
            obtain ⟨w, hwW, hπw⟩ := (hπ_in_sub r (by rwa [uIcc_of_ge hge])).1
            have hπeq : π (η s r) = π w := by
              rw [hη_π s hs_st r ⟨le_trans ht.1 hr.1, by linarith [hr.2, hT_mem.2]⟩, hπw]
            rcases (hπ_fib (η s r) w).mp hπeq with heq | hιeq
            · exact Or.inl (heq ▸ hwW)
            · exact Or.inr ⟨w, hwW, hιeq.symm⟩
          by_contra hnotW
          have hι_t : η s t ∈ ι '' W_last0 := (hsub_u ⟨t, ⟨le_rfl, hge⟩, rfl⟩).resolve_left hnotW
          have hconn : IsPreconnected (η s '' Icc t T_target) :=
            isPreconnected_Icc.image (η s) ((hη_cont_t s hs_st).mono (Icc_subset_Icc ht.1 (by linarith [hT_mem.2])))
          obtain ⟨q, _, hqW, hqιW⟩ := hconn W_last0 (ι '' W_last0) hWl_open hιW_open hsub_u
            ⟨η s T_target, ⟨T_target, ⟨hge, le_rfl⟩, rfl⟩, hηT_Wl⟩ ⟨η s t, ⟨t, ⟨le_rfl, hge⟩, rfl⟩, hι_t⟩
          exact Set.disjoint_left.mp hWl_disj hqW hqιW
      have hηt_eq : η s t = sec_last (γ s t) := by
        rw [← hη_π s hs_st t ht]
        exact (hsec_last_l (η s t) hηt_Wl).symm
      rw [hηt_eq]
      exact (hπ_in_sub t right_mem_uIcc).2
    -- Split into Case 1 (`γS0 U1 = q₀`, return `r`) vs Case 2 (`γS0 U1 = ι q₀`, return `r ∘ r`)!
    rcases hU_cases with ⟨hγS0_U1, hU_eq⟩ | ⟨hγS0_U1, hU_eq⟩
    · -- Case 1: 1-sheet return `r` with return time `τ_S(s) := ∫ r in 0..(τ s), (branchNorm (γ s r))⁻¹`:
      have hη0_T0 : η 0 (τ 0) = q₀ := by
        dsimp only [η, γS_fam]; rw [if_pos rfl]; exact hγS0_U1
      obtain ⟨δ_e, hδe_pos, hδe_le, hδe⟩ := hsheet_cont (τ 0) ⟨le_of_lt hT0_pos, by linarith⟩ Wloc hWloc_open (hη0_T0 ▸ hq₀_Wloc)
      obtain ⟨δ_τ, hδτ_pos, hδτ⟩ := Metric.continuousWithinAt_iff.mp (hτ_cont 0 ⟨neg_lt_zero.mpr hδ'_pos, hδ'_pos⟩)
        (min δ_e 1) (lt_min hδe_pos zero_lt_one)
      obtain ⟨δ_r, hδr_pos, hδr⟩ := Metric.continuousAt_iff.mp (hr_an 0 ⟨neg_lt_zero.mpr hδ'_pos, hδ'_pos⟩).continuousAt
        δ_S hδS_pos
      set δ'' : ℝ := min (min δ_e δ_τ) δ_r
      have hδ''_pos : 0 < δ'' := lt_min (lt_min hδe_pos hδτ_pos) hδr_pos
      have hδ''_le_stay : δ'' ≤ δ_stay := le_trans (min_le_left _ _) (le_trans (min_le_left _ _) hδe_le)
      have hδ''_le_S : δ'' ≤ δ_S := le_trans hδ''_le_stay (le_trans hδstay_le (min_le_right _ _))
      have hδ''_le_δ' : δ'' ≤ δ' := le_trans hδ''_le_stay (le_trans hδstay_le (min_le_left _ _))
      let τ_S : ℝ → ℝ := fun s => ∫ x in (0 : ℝ)..(τ s), (branchNorm (γ s x))⁻¹
      have hτ_mem : ∀ s ∈ Ioo (-δ'') δ'', τ s ∈ Icc (0 : ℝ) (2 * τ 0 + 1) := by
        intro s hs
        have hs' : s ∈ Ioo (-δ') δ' := ⟨lt_of_le_of_lt (neg_le_neg hδ''_le_δ') hs.1, lt_of_lt_of_le hs.2 hδ''_le_δ'⟩
        have hdt := hδτ hs' (by rw [Real.dist_eq, sub_zero, abs_lt]; exact
          ⟨lt_of_le_of_lt (neg_le_neg (le_trans (min_le_left _ _) (min_le_right _ _))) hs.1,
           lt_of_lt_of_le hs.2 (le_trans (min_le_left _ _) (min_le_right _ _))⟩)
        rw [Real.dist_eq] at hdt
        have h1 : |τ s - τ 0| < 1 := lt_of_lt_of_le hdt (min_le_right _ _)
        exact ⟨le_of_lt (hτ_pos s hs'), by linarith [(abs_lt.mp h1).2]⟩
      refine ⟨r, δ_S, ⟨hδS_pos, δ'', hδ''_pos, hδ''_le_S, hr_an.mono (Ioo_subset_Ioo (neg_le_neg hδ''_le_δ') hδ''_le_δ'),
        hr0, hr_d0, i₀, σ_S, τ_S, γS_fam, hσS_tgt, hσS_an, hσS0_eq ▸ ⟨0, hγS0_0⟩, hdet_σS,
        hint_cont_on hδ''_pos hδ''_le_stay τ (hτ_cont.mono (Ioo_subset_Ioo (neg_le_neg hδ''_le_δ') hδ''_le_δ')) hτ_mem,
        ?_, ?_, ?_, ?_, ?_⟩, hr_hyp⟩
      · -- `0 < τ_S s`:
        intro s hs
        have hs' : s ∈ Ioo (-δ') δ' := ⟨lt_of_le_of_lt (neg_le_neg hδ''_le_δ') hs.1, lt_of_lt_of_le hs.2 hδ''_le_δ'⟩
        have hs_st : s ∈ Ioo (-δ_stay) δ_stay := ⟨lt_of_le_of_lt (neg_le_neg hδ''_le_stay) hs.1, lt_of_lt_of_le hs.2 hδ''_le_stay⟩
        have hT_pos := hτ_pos s hs'
        have hT_mem := hτ_mem s hs
        have hcont_f : ContinuousOn (fun x => (branchNorm (γ s x))⁻¹) (Icc 0 (τ s)) :=
          (hbranchNorm_cont.comp (hγ_props s hs').1.1).continuousOn.inv₀
            (fun x hx => ne_of_gt ((hbranchNorm_pos_iff _).mpr (hstay s hs_st x ⟨hx.1, le_trans hx.2 hT_mem.2⟩)))
        have hle := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (le_of_lt hT_pos)
          intervalIntegrable_const (hcont_f.intervalIntegrable_of_Icc (le_of_lt hT_pos))
          (fun x hx => inv_anti₀ ((hbranchNorm_pos_iff _).mpr (hstay s hs_st x ⟨hx.1, le_trans hx.2 hT_mem.2⟩)) (hM_bp _))
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
        linarith [mul_pos hT_pos (inv_pos.mpr hM_bp_pos)]
      · -- `r s ∈ Ioo (-δ_S) δ_S`:
        intro s hs
        have h1 := hδr (by rw [Real.dist_eq, sub_zero, abs_lt]; exact
          ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩)
        rw [hr0, Real.dist_eq, sub_zero, abs_lt] at h1; exact h1
      · -- Return curve conditions:
        intro s hs
        have hs' : s ∈ Ioo (-δ') δ' := ⟨lt_of_le_of_lt (neg_le_neg hδ''_le_δ') hs.1, lt_of_lt_of_le hs.2 hδ''_le_δ'⟩
        have hs_st : s ∈ Ioo (-δ_stay) δ_stay := ⟨lt_of_le_of_lt (neg_le_neg hδ''_le_stay) hs.1, lt_of_lt_of_le hs.2 hδ''_le_stay⟩
        have hspec := hfam_spec s hs_st
        have hT_mem := hτ_mem s hs
        have hdt := hδτ hs' (by rw [Real.dist_eq, sub_zero, abs_lt]; exact
          ⟨lt_of_le_of_lt (neg_le_neg (le_trans (min_le_left _ _) (min_le_right _ _))) hs.1,
           lt_of_lt_of_le hs.2 (le_trans (min_le_left _ _) (min_le_right _ _))⟩)
        rw [Real.dist_eq] at hdt
        have hrs_S : r s ∈ Ioo (-δ_S) δ_S := by
          have h1 := hδr (by rw [Real.dist_eq, sub_zero, abs_lt]; exact
            ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩)
          rw [hr0, Real.dist_eq, sub_zero, abs_lt] at h1; exact h1
        refine ⟨hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.1, ?_, ?_⟩
        · have hW : γS_fam s (τ_S s) ∈ Wloc :=
            hδe s ⟨lt_of_le_of_lt (neg_le_neg (le_trans (min_le_left _ _) (min_le_left _ _))) hs.1,
              lt_of_lt_of_le hs.2 (le_trans (min_le_left _ _) (min_le_left _ _))⟩ (τ s) hT_mem (lt_of_lt_of_le hdt (min_le_left _ _))
          rw [hσS_inv (r s) hrs_S, ← hsec_left _ hW, hη_π s hs_st (τ s) hT_mem, (hγ_props s hs').2.2.1]
        · intro u hu hmem
          rcases hmem with ⟨_, ⟨y, hy, rfl⟩, hy_eq⟩
          have ht_gt : 0 < t_fam s u := by rw [← hspec.1]; exact hspec.2.1 hu.1
          have ht_lt : t_fam s u < τ s := by
            have := hspec.2.1 hu.2
            have hinv := hspec.2.2.2.2.1 (τ s) (fun x hx => hstay s hs_st x (by rw [uIcc_of_le hT_mem.1] at hx; exact ⟨hx.1, le_trans hx.2 hT_mem.2⟩))
            dsimp only [τ_S] at this; rw [hinv] at this; exact this
          have hπ_hit : γ s (t_fam s u) ∈ T2.invFun j '' (σ '' Ioo (-δ) δ) := by
            rw [← hspec.2.2.2.2.2.2.2 u, ← hy_eq, hσS_inv y hy, (hσS_in_Wloc y hy).2]
            exact ⟨σ y, ⟨y, ⟨lt_of_le_of_lt (neg_le_neg hδS_le) hy.1, lt_of_lt_of_le hy.2 hδS_le⟩, rfl⟩, rfl⟩
          exact (hγ_props s hs').2.2.2 (t_fam s u) ⟨ht_gt, ht_lt⟩ hπ_hit
      · dsimp only [γS_fam, τ_S]; rw [if_pos rfl]; rw [hU_eq] at hU_per; exact hU_per
      · dsimp only [γS_fam]; rw [if_pos rfl]
    · -- Case 2: 2-sheet return `r ∘ r` with return time `τ_S(s) := ∫ x in 0..(τ s + τ (r s)), (branchNorm (γ s x))⁻¹`:
      have hη0_T0 : η 0 (τ 0) = ι q₀ := by dsimp only [η, γS_fam]; rw [if_pos rfl]; exact hγS0_U1
      have hιWloc_open : IsOpen (ι '' Wloc) := by
        have heq : ι '' Wloc = ι ⁻¹' Wloc := by
          ext q; simp only [mem_image, mem_preimage]
          exact ⟨fun ⟨a, ha, haeq⟩ => by rw [← haeq, hι_inv]; exact ha, fun hq => ⟨ι q, hq, hι_inv q⟩⟩
        rw [heq]; exact hWloc_open.preimage hι_cont
      have hη0_2T0 : η 0 (2 * τ 0) = q₀ := by
        have h2U : ∫ x in (0 : ℝ)..(2 * τ 0), (branchNorm (γ 0 x))⁻¹ = 2 * U1 := by
          have hcont_all : Continuous (fun x => (branchNorm (γ 0 x))⁻¹) :=
            (hbranchNorm_cont.comp (hγ_props 0 ⟨neg_lt_zero.mpr hδ'_pos, hδ'_pos⟩).1.1).inv₀
              (fun x => ne_of_gt ((hbranchNorm_pos_iff _).mpr (hO_notB _ (hγ0_range ▸ ⟨x, rfl⟩))))
          have hadd := intervalIntegral.integral_add_adjacent_intervals
            (hcont_all.intervalIntegrable (μ := MeasureTheory.volume) 0 (τ 0))
            (hcont_all.intervalIntegrable (μ := MeasureTheory.volume) (τ 0) (τ 0 + τ 0))
          have hsh := intervalIntegral.integral_comp_add_right (f := fun x => (branchNorm (γ 0 x))⁻¹) (a := 0) (b := τ 0) (τ 0)
          rw [zero_add] at hsh
          have hper_int : ∫ x in (0 : ℝ)..(τ 0), (branchNorm (γ 0 (x + τ 0)))⁻¹ = U1 := by
            refine intervalIntegral.integral_congr fun x _ => ?_; rw [hγ0_per x]
          dsimp only [U1] at hper_int ⊢
          rw [two_mul, ← hadd, ← hsh, hper_int, two_mul]
        dsimp only [η, γS_fam]; rw [if_pos rfl, h2U]
        have := hU_per 0; rw [zero_add, hU_eq, hγS0_0] at this; exact this
      obtain ⟨δ_e1, hδe1_pos, hδe1_le, hδe1⟩ := hsheet_cont (τ 0) ⟨le_of_lt hT0_pos, by linarith⟩
        (ι '' Wloc) hιWloc_open (hη0_T0 ▸ ⟨q₀, hq₀_Wloc, rfl⟩)
      obtain ⟨δ_e2, hδe2_pos, hδe2_le, hδe2⟩ := hsheet_cont (2 * τ 0) ⟨by linarith, le_rfl⟩
        Wloc hWloc_open (hη0_2T0 ▸ hq₀_Wloc)
      let T2fun : ℝ → ℝ := fun s => τ s + τ (r s)
      have hr_cont0 : ContinuousAt r 0 := (hr_an 0 ⟨neg_lt_zero.mpr hδ'_pos, hδ'_pos⟩).continuousAt
      obtain ⟨δ_r1, hδr1_pos, hδr1⟩ := Metric.continuousAt_iff.mp hr_cont0 (min δ' δ_S) (lt_min hδ'_pos hδS_pos)
      have hrr_an0 : AnalyticAt ℝ (fun s => r (r s)) 0 :=
        (hr_an (r 0) (by rw [hr0]; exact ⟨neg_lt_zero.mpr hδ'_pos, hδ'_pos⟩)).comp (hr_an 0 ⟨neg_lt_zero.mpr hδ'_pos, hδ'_pos⟩)
      obtain ⟨δ_r2, hδr2_pos, hδr2⟩ := Metric.continuousAt_iff.mp hrr_an0.continuousAt δ_S hδS_pos
      have hT2_cont : ContinuousOn T2fun (Ioo (-min δ' δ_r1) (min δ' δ_r1)) := by
        refine (hτ_cont.mono (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _))).add ?_
        refine hτ_cont.comp (fun s hs => (hr_an s ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hs.1,
          lt_of_lt_of_le hs.2 (min_le_left _ _)⟩).continuousAt.continuousWithinAt) ?_
        intro s hs
        have h1 := hδr1 (by rw [Real.dist_eq, sub_zero, abs_lt]; exact
          ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩)
        rw [hr0, Real.dist_eq, sub_zero, abs_lt] at h1
        exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) h1.1, lt_of_lt_of_le h1.2 (min_le_left _ _)⟩
      obtain ⟨δ_τ1, hδτ1_pos, hδτ1⟩ := Metric.continuousWithinAt_iff.mp (hτ_cont 0 ⟨neg_lt_zero.mpr hδ'_pos, hδ'_pos⟩)
        (min δ_e1 1) (lt_min hδe1_pos zero_lt_one)
      obtain ⟨δ_τ2, hδτ2_pos, hδτ2⟩ := Metric.continuousWithinAt_iff.mp
        (hT2_cont 0 ⟨neg_lt_zero.mpr (lt_min hδ'_pos hδr1_pos), lt_min hδ'_pos hδr1_pos⟩)
        (min δ_e2 1) (lt_min hδe2_pos zero_lt_one)
      set δ'' : ℝ := min (min (min δ_e1 δ_e2) (min δ_r1 δ_r2)) (min δ_τ1 δ_τ2)
      have hδ''_pos : 0 < δ'' := lt_min (lt_min (lt_min hδe1_pos hδe2_pos) (lt_min hδr1_pos hδr2_pos)) (lt_min hδτ1_pos hδτ2_pos)
      have hδ''_le_e1 : δ'' ≤ δ_e1 := le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
      have hδ''_le_e2 : δ'' ≤ δ_e2 := le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
      have hδ''_le_r1 : δ'' ≤ δ_r1 := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
      have hδ''_le_r2 : δ'' ≤ δ_r2 := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
      have hδ''_le_τ1 : δ'' ≤ δ_τ1 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hδ''_le_τ2 : δ'' ≤ δ_τ2 := le_trans (min_le_right _ _) (min_le_right _ _)
      have hδ''_le_stay : δ'' ≤ δ_stay := le_trans hδ''_le_e1 hδe1_le
      have hδ''_le_S : δ'' ≤ δ_S := le_trans hδ''_le_stay (le_trans hδstay_le (min_le_right _ _))
      have hδ''_le_δ' : δ'' ≤ δ' := le_trans hδ''_le_stay (le_trans hδstay_le (min_le_left _ _))
      let τ_S : ℝ → ℝ := fun s => ∫ x in (0 : ℝ)..(T2fun s), (branchNorm (γ s x))⁻¹
      have hT2_mem : ∀ s ∈ Ioo (-δ'') δ'', T2fun s ∈ Icc (0 : ℝ) (2 * τ 0 + 1) := by
        intro s hs
        have hs1 : s ∈ Ioo (-min δ' δ_r1) (min δ' δ_r1) :=
          ⟨lt_of_le_of_lt (neg_le_neg (le_min hδ''_le_δ' hδ''_le_r1)) hs.1,
           lt_of_lt_of_le hs.2 (le_min hδ''_le_δ' hδ''_le_r1)⟩
        have hdt := hδτ2 hs1 (by rw [Real.dist_eq, sub_zero, abs_lt]; exact
          ⟨lt_of_le_of_lt (neg_le_neg hδ''_le_τ2) hs.1, lt_of_lt_of_le hs.2 hδ''_le_τ2⟩)
        rw [Real.dist_eq] at hdt
        have hT20 : T2fun 0 = 2 * τ 0 := by dsimp only [T2fun]; rw [hr0]; ring
        rw [hT20] at hdt
        have h1 : |T2fun s - 2 * τ 0| < 1 := lt_of_lt_of_le hdt (min_le_right _ _)
        have hs' : s ∈ Ioo (-δ') δ' := ⟨lt_of_le_of_lt (neg_le_neg hδ''_le_δ') hs.1, lt_of_lt_of_le hs.2 hδ''_le_δ'⟩
        have hrs' : r s ∈ Ioo (-δ') δ' := by
          have h2 := hδr1 (by rw [Real.dist_eq, sub_zero, abs_lt]; exact
            ⟨lt_of_le_of_lt (neg_le_neg hδ''_le_r1) hs.1, lt_of_lt_of_le hs.2 hδ''_le_r1⟩)
          rw [hr0, Real.dist_eq, sub_zero, abs_lt] at h2
          exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) h2.1, lt_of_lt_of_le h2.2 (min_le_left _ _)⟩
        exact ⟨le_of_lt (add_pos (hτ_pos s hs') (hτ_pos (r s) hrs')), by linarith [(abs_lt.mp h1).2]⟩
      have hrr_deriv : deriv (fun s => r (r s)) 0 = (deriv r 0) ^ 2 := by
        have hd1 : HasDerivAt r (deriv r 0) 0 := (hr_an 0 ⟨neg_lt_zero.mpr hδ'_pos, hδ'_pos⟩).differentiableAt.hasDerivAt
        have hd2 : HasDerivAt r (deriv r 0) (r 0) := by rwa [hr0]
        have hcomp : HasDerivAt (fun s => r (r s)) (deriv r 0 * deriv r 0) 0 := hd2.comp 0 hd1
        rw [hcomp.deriv, sq]
      have hrr_d0 : deriv (fun s => r (r s)) 0 ≠ 0 := by rw [hrr_deriv]; exact pow_ne_zero 2 hr_d0
      have hrr_hyp : |deriv (fun s => r (r s)) 0| ≠ 1 := by
        rw [hrr_deriv, abs_pow]; intro h1
        have hpos : 0 ≤ |deriv r 0| := abs_nonneg _
        exact hr_hyp (by nlinarith)
      refine ⟨fun s => r (r s), δ_S, ⟨hδS_pos, δ'', hδ''_pos, hδ''_le_S, ?_, by dsimp only; rw [hr0, hr0], hrr_d0,
        i₀, σ_S, τ_S, γS_fam, hσS_tgt, hσS_an, hσS0_eq ▸ ⟨0, hγS0_0⟩, hdet_σS,
        hint_cont_on hδ''_pos hδ''_le_stay T2fun
          (hT2_cont.mono (Ioo_subset_Ioo (neg_le_neg (le_min hδ''_le_δ' hδ''_le_r1)) (le_min hδ''_le_δ' hδ''_le_r1))) hT2_mem,
        ?_, ?_, ?_, ?_, ?_⟩, hrr_hyp⟩
      · intro s hs
        have hs' : s ∈ Ioo (-δ') δ' := ⟨lt_of_le_of_lt (neg_le_neg hδ''_le_δ') hs.1, lt_of_lt_of_le hs.2 hδ''_le_δ'⟩
        have hrs' : r s ∈ Ioo (-δ') δ' := by
          have h2 := hδr1 (by rw [Real.dist_eq, sub_zero, abs_lt]; exact
            ⟨lt_of_le_of_lt (neg_le_neg hδ''_le_r1) hs.1, lt_of_lt_of_le hs.2 hδ''_le_r1⟩)
          rw [hr0, Real.dist_eq, sub_zero, abs_lt] at h2
          exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) h2.1, lt_of_lt_of_le h2.2 (min_le_left _ _)⟩
        exact (hr_an (r s) hrs').comp (hr_an s hs')
      · intro s hs
        have hs' : s ∈ Ioo (-δ') δ' := ⟨lt_of_le_of_lt (neg_le_neg hδ''_le_δ') hs.1, lt_of_lt_of_le hs.2 hδ''_le_δ'⟩
        have hs_st : s ∈ Ioo (-δ_stay) δ_stay := ⟨lt_of_le_of_lt (neg_le_neg hδ''_le_stay) hs.1, lt_of_lt_of_le hs.2 hδ''_le_stay⟩
        have hrs' : r s ∈ Ioo (-δ') δ' := by
          have h2 := hδr1 (by rw [Real.dist_eq, sub_zero, abs_lt]; exact
            ⟨lt_of_le_of_lt (neg_le_neg hδ''_le_r1) hs.1, lt_of_lt_of_le hs.2 hδ''_le_r1⟩)
          rw [hr0, Real.dist_eq, sub_zero, abs_lt] at h2
          exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) h2.1, lt_of_lt_of_le h2.2 (min_le_left _ _)⟩
        have hT_pos : 0 < T2fun s := add_pos (hτ_pos s hs') (hτ_pos (r s) hrs')
        have hTm := hT2_mem s hs
        have hcont_f : ContinuousOn (fun x => (branchNorm (γ s x))⁻¹) (Icc 0 (T2fun s)) :=
          (hbranchNorm_cont.comp (hγ_props s hs').1.1).continuousOn.inv₀
            (fun x hx => ne_of_gt ((hbranchNorm_pos_iff _).mpr (hstay s hs_st x ⟨hx.1, le_trans hx.2 hTm.2⟩)))
        have hle := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (le_of_lt hT_pos)
          intervalIntegrable_const (hcont_f.intervalIntegrable_of_Icc (le_of_lt hT_pos))
          (fun x hx => inv_anti₀ ((hbranchNorm_pos_iff _).mpr (hstay s hs_st x ⟨hx.1, le_trans hx.2 hTm.2⟩)) (hM_bp _))
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
        linarith [mul_pos hT_pos (inv_pos.mpr hM_bp_pos)]
      · intro s hs
        have h1 := hδr2 (by rw [Real.dist_eq, sub_zero, abs_lt]; exact
          ⟨lt_of_le_of_lt (neg_le_neg hδ''_le_r2) hs.1, lt_of_lt_of_le hs.2 hδ''_le_r2⟩)
        rw [hr0, hr0, Real.dist_eq, sub_zero, abs_lt] at h1; exact h1
      · intro s hs
        have hs' : s ∈ Ioo (-δ') δ' := ⟨lt_of_le_of_lt (neg_le_neg hδ''_le_δ') hs.1, lt_of_lt_of_le hs.2 hδ''_le_δ'⟩
        have hs_st : s ∈ Ioo (-δ_stay) δ_stay := ⟨lt_of_le_of_lt (neg_le_neg hδ''_le_stay) hs.1, lt_of_lt_of_le hs.2 hδ''_le_stay⟩
        have hrs' : r s ∈ Ioo (-δ') δ' := by
          have h2 := hδr1 (by rw [Real.dist_eq, sub_zero, abs_lt]; exact
            ⟨lt_of_le_of_lt (neg_le_neg hδ''_le_r1) hs.1, lt_of_lt_of_le hs.2 hδ''_le_r1⟩)
          rw [hr0, Real.dist_eq, sub_zero, abs_lt] at h2
          exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) h2.1, lt_of_lt_of_le h2.2 (min_le_left _ _)⟩
        have hrrs_S : r (r s) ∈ Ioo (-δ_S) δ_S := by
          have h1 := hδr2 (by rw [Real.dist_eq, sub_zero, abs_lt]; exact
            ⟨lt_of_le_of_lt (neg_le_neg hδ''_le_r2) hs.1, lt_of_lt_of_le hs.2 hδ''_le_r2⟩)
          rw [hr0, hr0, Real.dist_eq, sub_zero, abs_lt] at h1; exact h1
        have hspec := hfam_spec s hs_st
        have hTm := hT2_mem s hs
        -- Key shift identity: `γ s (t + τ s) = γ (r s) t`:
        have hγ_sh : ∀ t, γ s (t + τ s) = γ (r s) t := by
          have hsh := isIntegralCurve_shift (hγ_props s hs').1 (τ s)
          have h0 : γ s (0 + τ s) = γ (r s) 0 := by
            rw [zero_add, (hγ_props s hs').2.2.1, (hγ_props (r s) hrs').2.1]
          intro t; exact congrFun (integralCurve_unique hsh (hγ_props (r s) hrs').1 h0) t
        refine ⟨hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.1, ?_, ?_⟩
        · have hs1 : s ∈ Ioo (-min δ' δ_r1) (min δ' δ_r1) :=
            ⟨lt_of_le_of_lt (neg_le_neg (le_min hδ''_le_δ' hδ''_le_r1)) hs.1,
             lt_of_lt_of_le hs.2 (le_min hδ''_le_δ' hδ''_le_r1)⟩
          have hdt2 := hδτ2 hs1 (by rw [Real.dist_eq, sub_zero, abs_lt]; exact
            ⟨lt_of_le_of_lt (neg_le_neg hδ''_le_τ2) hs.1, lt_of_lt_of_le hs.2 hδ''_le_τ2⟩)
          rw [Real.dist_eq] at hdt2
          have hT20 : T2fun 0 = 2 * τ 0 := by dsimp only [T2fun]; rw [hr0]; ring
          rw [hT20] at hdt2
          have hW : γS_fam s (τ_S s) ∈ Wloc :=
            hδe2 s ⟨lt_of_le_of_lt (neg_le_neg hδ''_le_e2) hs.1, lt_of_lt_of_le hs.2 hδ''_le_e2⟩
              (T2fun s) hTm (lt_of_lt_of_le hdt2 (min_le_left _ _))
          rw [hσS_inv (r (r s)) hrrs_S, ← hsec_left _ hW, hη_π s hs_st (T2fun s) hTm]
          have hval : γ s (T2fun s) = T2.invFun j (σ (r (r s))) := by
            dsimp only [T2fun]; rw [add_comm, hγ_sh (τ (r s)), (hγ_props (r s) hrs').2.2.1]
          rw [hval]
        · intro u hu hmem
          rcases hmem with ⟨_, ⟨y, hy, rfl⟩, hy_eq⟩
          have ht_gt : 0 < t_fam s u := by rw [← hspec.1]; exact hspec.2.1 hu.1
          have ht_lt : t_fam s u < T2fun s := by
            have := hspec.2.1 hu.2
            have hinv := hspec.2.2.2.2.1 (T2fun s) (fun x hx => hstay s hs_st x (by rw [uIcc_of_le hTm.1] at hx; exact ⟨hx.1, le_trans hx.2 hTm.2⟩))
            dsimp only [τ_S] at this; rw [hinv] at this; exact this
          rcases lt_trichotomy (t_fam s u) (τ s) with hlt1 | heq1 | hgt1
          · have hπ_hit : γ s (t_fam s u) ∈ T2.invFun j '' (σ '' Ioo (-δ) δ) := by
              rw [← hspec.2.2.2.2.2.2.2 u, ← hy_eq, hσS_inv y hy, (hσS_in_Wloc y hy).2]
              exact ⟨σ y, ⟨y, ⟨lt_of_le_of_lt (neg_le_neg hδS_le) hy.1, lt_of_lt_of_le hy.2 hδS_le⟩, rfl⟩, rfl⟩
            exact (hγ_props s hs').2.2.2 (t_fam s u) ⟨ht_gt, hlt1⟩ hπ_hit
          · -- At `t_fam s u = τ s`, `γS_fam s u = η s (τ s) ∈ ι '' Wloc`, contradicting `S.invFun i₀ (σ_S y) ∈ Wloc`!
            have hu_eq : u = ∫ x in (0 : ℝ)..(τ s), (branchNorm (γ s x))⁻¹ := by
              apply hspec.2.1.injective
              rw [heq1, hspec.2.2.2.2.1 (τ s) (fun x hx => hstay s hs_st x (by
                rw [uIcc_of_le (le_of_lt (hτ_pos s hs'))] at hx
                exact ⟨hx.1, le_trans hx.2 (le_trans (by dsimp only [T2fun]; linarith [hτ_pos (r s) hrs']) hTm.2)⟩))]
            have hdt1 := hδτ1 hs' (by rw [Real.dist_eq, sub_zero, abs_lt]; exact
              ⟨lt_of_le_of_lt (neg_le_neg hδ''_le_τ1) hs.1, lt_of_lt_of_le hs.2 hδ''_le_τ1⟩)
            rw [Real.dist_eq] at hdt1
            have hιW : γS_fam s u ∈ ι '' Wloc := by
              rw [hu_eq]
              exact hδe1 s ⟨lt_of_le_of_lt (neg_le_neg hδ''_le_e1) hs.1, lt_of_lt_of_le hs.2 hδ''_le_e1⟩
                (τ s) ⟨le_of_lt (hτ_pos s hs'), le_trans (by dsimp only [T2fun]; linarith [hτ_pos (r s) hrs']) hTm.2⟩
                (lt_of_lt_of_le hdt1 (min_le_left _ _))
            have hW_y : γS_fam s u ∈ Wloc := by rw [← hy_eq, hσS_inv y hy]; exact (hσS_in_Wloc y hy).1
            exact Set.disjoint_left.mp hWloc_disj hW_y hιW
          · have hπ_hit : γ (r s) (t_fam s u - τ s) ∈ T2.invFun j '' (σ '' Ioo (-δ) δ) := by
              rw [← hγ_sh (t_fam s u - τ s), sub_add_cancel, ← hspec.2.2.2.2.2.2.2 u, ← hy_eq,
                hσS_inv y hy, (hσS_in_Wloc y hy).2]
              exact ⟨σ y, ⟨y, ⟨lt_of_le_of_lt (neg_le_neg hδS_le) hy.1, lt_of_lt_of_le hy.2 hδS_le⟩, rfl⟩, rfl⟩
            exact (hγ_props (r s) hrs').2.2.2 (t_fam s u - τ s) ⟨by linarith, by dsimp only [T2fun] at ht_lt; linarith⟩ hπ_hit
      · dsimp only [γS_fam, τ_S, T2fun]; rw [if_pos rfl, hr0]
        have h2U : ∫ x in (0 : ℝ)..(τ 0 + τ 0), (branchNorm (γ 0 x))⁻¹ = 2 * U1 := by
          have hcont_all : Continuous (fun x => (branchNorm (γ 0 x))⁻¹) :=
            (hbranchNorm_cont.comp (hγ_props 0 ⟨neg_lt_zero.mpr hδ'_pos, hδ'_pos⟩).1.1).inv₀
              (fun x => ne_of_gt ((hbranchNorm_pos_iff _).mpr (hO_notB _ (hγ0_range ▸ ⟨x, rfl⟩))))
          have hadd := intervalIntegral.integral_add_adjacent_intervals
            (hcont_all.intervalIntegrable (μ := MeasureTheory.volume) 0 (τ 0))
            (hcont_all.intervalIntegrable (μ := MeasureTheory.volume) (τ 0) (τ 0 + τ 0))
          have hsh := intervalIntegral.integral_comp_add_right (f := fun x => (branchNorm (γ 0 x))⁻¹) (a := 0) (b := τ 0) (τ 0)
          rw [zero_add] at hsh
          have hper_int : ∫ x in (0 : ℝ)..(τ 0), (branchNorm (γ 0 (x + τ 0)))⁻¹ = U1 := by
            refine intervalIntegral.integral_congr fun x _ => ?_; rw [hγ0_per x]
          rw [← hadd, ← hsh, hper_int]; ring
        rw [h2U, ← hU_eq]; exact hU_per
      · dsimp only [γS_fam]; rw [if_pos rfl]
  -- Now map `Good = {O | IsHyperbolicPeriodicOrbit XT O ∧ Disjoint O B}` injectively into `{O_S | IsHyperbolicPeriodicOrbit XS O_S}`!
  let Good : Set (Set T2.carrier) := {O | IsHyperbolicPeriodicOrbit XT O ∧ Disjoint O B}
  let liftFn : Set T2.carrier → Set S.carrier := fun O =>
    if h : O ∈ Good then Classical.choose (hlift_orbit O h.1 h.2) else ∅
  have hlift_maps : MapsTo liftFn Good {O_S : Set S.carrier | IsHyperbolicPeriodicOrbit XS O_S} := by
    intro O hO; dsimp only [liftFn]; rw [dif_pos hO]; exact (Classical.choose_spec (hlift_orbit O hO.1 hO.2)).1
  have hlift_inj : Set.InjOn liftFn Good := by
    intro O₁ hO₁ O₂ hO₂ heq
    dsimp only [liftFn] at heq; rw [dif_pos hO₁, dif_pos hO₂] at heq
    have h1 := (Classical.choose_spec (hlift_orbit O₁ hO₁.1 hO₁.2)).2
    have h2 := (Classical.choose_spec (hlift_orbit O₂ hO₂.1 hO₂.2)).2
    rw [← h1, heq, h2]
  calc (N : ℕ∞) ≤ Good.encard := hGood_card
    _ = (liftFn '' Good).encard := (hlift_inj.encard_image).symm
    _ ≤ {O_S : Set S.carrier | IsHyperbolicPeriodicOrbit XS O_S}.encard := Set.encard_le_encard hlift_maps.image_subset

/-! ## 5. Real projective blow-up `N_h → T²` (`h ≥ 3`) -/

lemma blowupFactor_add_int (h : ℕ) (t x : ℝ) (k₁ k₂ : ℤ) :
    blowupFactor h (t + (k₁ : ℝ) * (2 * Real.pi)) (x + (k₂ : ℝ) * (2 * Real.pi)) = blowupFactor h t x := by
  unfold blowupFactor
  refine Finset.prod_congr rfl fun j _ => ?_
  have h1 : t + (k₁ : ℝ) * (2 * Real.pi) - (blowupCenter h j).1 =
      (t - (blowupCenter h j).1) + (k₁ : ℝ) * (2 * Real.pi) := by ring
  have h2 : x + (k₂ : ℝ) * (2 * Real.pi) - (blowupCenter h j).2 =
      (x - (blowupCenter h j).2) + (k₂ : ℝ) * (2 * Real.pi) := by ring
  rw [h1, h2, Real.cos_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]

lemma blowupFactor_nonneg (h : ℕ) (t x : ℝ) : 0 ≤ blowupFactor h t x := by
  unfold blowupFactor
  refine Finset.prod_nonneg fun j _ => ?_
  linarith [Real.cos_le_one (t - (blowupCenter h j).1), Real.cos_le_one (x - (blowupCenter h j).2)]

lemma two_sub_cos_sub_cos_eq_zero_iff (a b : ℝ) :
    2 - Real.cos a - Real.cos b = 0 ↔
      ((a : AddCircle (2 * Real.pi)) = 0 ∧ (b : AddCircle (2 * Real.pi)) = 0) := by
  have hca := Real.cos_le_one a
  have hcb := Real.cos_le_one b
  constructor
  · intro h0
    have ha1 : Real.cos a = 1 := by linarith
    have hb1 : Real.cos b = 1 := by linarith
    have ha0 : Real.cos a = Real.cos 0 := by rw [ha1, Real.cos_zero]
    have hb0 : Real.cos b = Real.cos 0 := by rw [hb1, Real.cos_zero]
    rcases Real.cos_eq_cos_iff.mp ha0 with ⟨k₁, h1 | h1⟩ <;>
    rcases Real.cos_eq_cos_iff.mp hb0 with ⟨k₂, h2 | h2⟩
    · exact ⟨(modTwoPi_eq_iff_addCircle a 0).mpr ⟨-k₁, by push_cast; linarith⟩,
             (modTwoPi_eq_iff_addCircle b 0).mpr ⟨-k₂, by push_cast; linarith⟩⟩
    · exact ⟨(modTwoPi_eq_iff_addCircle a 0).mpr ⟨-k₁, by push_cast; linarith⟩,
             (modTwoPi_eq_iff_addCircle b 0).mpr ⟨k₂, by push_cast; linarith⟩⟩
    · exact ⟨(modTwoPi_eq_iff_addCircle a 0).mpr ⟨k₁, by push_cast; linarith⟩,
             (modTwoPi_eq_iff_addCircle b 0).mpr ⟨-k₂, by push_cast; linarith⟩⟩
    · exact ⟨(modTwoPi_eq_iff_addCircle a 0).mpr ⟨k₁, by push_cast; linarith⟩,
             (modTwoPi_eq_iff_addCircle b 0).mpr ⟨k₂, by push_cast; linarith⟩⟩
  · rintro ⟨ha, hb⟩
    obtain ⟨k₁, hk₁⟩ := (modTwoPi_eq_iff_addCircle a 0).mp ha
    obtain ⟨k₂, hk₂⟩ := (modTwoPi_eq_iff_addCircle b 0).mp hb
    rw [hk₁, hk₂, zero_add, zero_add]
    have h1 : Real.cos ((k₁ : ℝ) * (2 * Real.pi)) = 1 := by
      have := Real.cos_add_int_mul_two_pi 0 k₁; simpa using this
    have h2 : Real.cos ((k₂ : ℝ) * (2 * Real.pi)) = 1 := by
      have := Real.cos_add_int_mul_two_pi 0 k₂; simpa using this
    rw [h1, h2]; ring

lemma blowupFactor_eq_zero_iff (h : ℕ) (t x : ℝ) :
    blowupFactor h t x = 0 ↔
      ∃ j : Fin (h - 2),
        ((t : AddCircle (2 * Real.pi)), (x : AddCircle (2 * Real.pi))) =
          (((blowupCenter h j).1 : AddCircle (2 * Real.pi)),
           ((blowupCenter h j).2 : AddCircle (2 * Real.pi))) := by
  unfold blowupFactor
  rw [Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨j, _, hj⟩
    obtain ⟨h1, h2⟩ := (two_sub_cos_sub_cos_eq_zero_iff _ _).mp hj
    obtain ⟨k₁, hk₁⟩ := (modTwoPi_eq_iff_addCircle _ 0).mp h1
    obtain ⟨k₂, hk₂⟩ := (modTwoPi_eq_iff_addCircle _ 0).mp h2
    refine ⟨j, Prod.ext ?_ ?_⟩
    · exact (modTwoPi_eq_iff_addCircle _ _).mpr ⟨k₁, by linarith⟩
    · exact (modTwoPi_eq_iff_addCircle _ _).mpr ⟨k₂, by linarith⟩
  · rintro ⟨j, hj⟩
    refine ⟨j, Finset.mem_univ j, (two_sub_cos_sub_cos_eq_zero_iff _ _).mpr ⟨?_, ?_⟩⟩
    · obtain ⟨k₁, hk₁⟩ := (modTwoPi_eq_iff_addCircle _ _).mp (congrArg Prod.fst hj)
      exact (modTwoPi_eq_iff_addCircle _ 0).mpr ⟨k₁, by linarith⟩
    · obtain ⟨k₂, hk₂⟩ := (modTwoPi_eq_iff_addCircle _ _).mp (congrArg Prod.snd hj)
      exact (modTwoPi_eq_iff_addCircle _ 0).mpr ⟨k₂, by linarith⟩

lemma blowupFactor_analyticOn (h : ℕ) :
    AnalyticOnNhd ℝ (fun u : Fin 2 → ℝ => blowupFactor h (u 0) (u 1)) Set.univ := by
  intro u _
  have hu0 : AnalyticAt ℝ (fun p : Fin 2 → ℝ => p 0) u :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).analyticAt u
  have hu1 : AnalyticAt ℝ (fun p : Fin 2 → ℝ => p 1) u :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).analyticAt u
  unfold blowupFactor
  exact Finset.analyticAt_fun_prod Finset.univ fun j _ =>
    (analyticAt_const.sub (Real.analyticAt_cos.comp (hu0.sub analyticAt_const))).sub
      (Real.analyticAt_cos.comp (hu1.sub analyticAt_const))

/-- Exact real analytic quotient `blowupFactor h (c_j.1 + s, c_j.2 + s * w) / s` (or swapped
when `swap = true`) extending smoothly across the exceptional divisor `s = 0` via `realSinc`. -/
noncomputable def blowupFactorQuot (h : ℕ) (j₀ : Fin (h - 2)) (swap : Bool) (s w : ℝ) : ℝ :=
  let c := blowupCenter h j₀
  let t := if swap then c.1 + s * w else c.1 + s
  let x := if swap then c.2 + s else c.2 + s * w
  s * ((1 / 2) * (realSinc (s / 2)) ^ 2 + (w ^ 2 / 2) * (realSinc (s * w / 2)) ^ 2) *
    ∏ k ∈ Finset.univ.erase j₀,
      (2 - Real.cos (t - (blowupCenter h k).1) - Real.cos (x - (blowupCenter h k).2))

lemma mul_blowupFactorQuot (h : ℕ) (j₀ : Fin (h - 2)) (swap : Bool) (s w : ℝ) :
    let c := blowupCenter h j₀
    let t := if swap then c.1 + s * w else c.1 + s
    let x := if swap then c.2 + s else c.2 + s * w
    s * blowupFactorQuot h j₀ swap s w = blowupFactor h t x := by
  intro c t x
  unfold blowupFactor blowupFactorQuot
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
  dsimp only [c, t, x]
  have hfac : 2 - Real.cos ((if swap then (blowupCenter h j₀).1 + s * w else (blowupCenter h j₀).1 + s) - (blowupCenter h j₀).1) -
      Real.cos ((if swap then (blowupCenter h j₀).2 + s else (blowupCenter h j₀).2 + s * w) - (blowupCenter h j₀).2) =
      s * (s * ((1 / 2) * (realSinc (s / 2)) ^ 2 + (w ^ 2 / 2) * (realSinc (s * w / 2)) ^ 2)) := by
    cases swap
    · simp only [Bool.false_eq_true, ↓reduceIte, add_sub_cancel_left]
      have h1 := one_sub_cos_eq_sq_realSinc s
      have h2 := one_sub_cos_eq_sq_realSinc (s * w)
      linarith [h1, h2]
    · simp only [↓reduceIte, add_sub_cancel_left]
      have h1 := one_sub_cos_eq_sq_realSinc s
      have h2 := one_sub_cos_eq_sq_realSinc (s * w)
      linarith [h1, h2]
  rw [hfac]; ring

lemma blowupFactorQuot_analyticOn (h : ℕ) (j₀ : Fin (h - 2)) (swap : Bool) :
    AnalyticOnNhd ℝ (fun u : Fin 2 → ℝ => blowupFactorQuot h j₀ swap (u 0) (u 1)) Set.univ := by
  intro u _
  have hs : AnalyticAt ℝ (fun p : Fin 2 → ℝ => p 0) u :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).analyticAt u
  have hw : AnalyticAt ℝ (fun p : Fin 2 → ℝ => p 1) u :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).analyticAt u
  have hsinc1 : AnalyticAt ℝ (fun p : Fin 2 → ℝ => realSinc (p 0 / 2)) u :=
    (realSinc_analyticOnNhd _ (mem_univ _)).comp (hs.div analyticAt_const (by norm_num))
  have hsinc2 : AnalyticAt ℝ (fun p : Fin 2 → ℝ => realSinc (p 0 * p 1 / 2)) u :=
    (realSinc_analyticOnNhd _ (mem_univ _)).comp ((hs.mul hw).div analyticAt_const (by norm_num))
  have hpre : AnalyticAt ℝ (fun p : Fin 2 → ℝ =>
      p 0 * ((1 / 2) * (realSinc (p 0 / 2)) ^ 2 + (p 1 ^ 2 / 2) * (realSinc (p 0 * p 1 / 2)) ^ 2)) u :=
    hs.mul ((analyticAt_const.mul (hsinc1.pow 2)).add (((hw.pow 2).div analyticAt_const (by norm_num)).mul (hsinc2.pow 2)))
  have ht : AnalyticAt ℝ (fun p : Fin 2 → ℝ =>
      if swap then (blowupCenter h j₀).1 + p 0 * p 1 else (blowupCenter h j₀).1 + p 0) u := by
    cases swap <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact analyticAt_const.add hs
    · exact analyticAt_const.add (hs.mul hw)
  have hx : AnalyticAt ℝ (fun p : Fin 2 → ℝ =>
      if swap then (blowupCenter h j₀).2 + p 0 else (blowupCenter h j₀).2 + p 0 * p 1) u := by
    cases swap <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact analyticAt_const.add (hs.mul hw)
    · exact analyticAt_const.add hs
  have hprod : AnalyticAt ℝ (fun p : Fin 2 → ℝ =>
      ∏ k ∈ Finset.univ.erase j₀,
        (2 - Real.cos ((if swap then (blowupCenter h j₀).1 + p 0 * p 1 else (blowupCenter h j₀).1 + p 0) - (blowupCenter h k).1) -
          Real.cos ((if swap then (blowupCenter h j₀).2 + p 0 else (blowupCenter h j₀).2 + p 0 * p 1) - (blowupCenter h k).2))) u :=
    Finset.analyticAt_fun_prod _ fun k _ =>
      (analyticAt_const.sub (Real.analyticAt_cos.comp (ht.sub analyticAt_const))).sub
        (Real.analyticAt_cos.comp (hx.sub analyticAt_const))
  exact hpre.mul hprod

set_option maxHeartbeats 1600000 in
/-- **Nonorientable blow-up (`N_h = #^h ℝP²`, `h ≥ 3`) counterexample:**
Multiplying any torus family with unbounded hyperbolic periodic orbits by `blowupFactor h`
extends real-analytically across the `h - 2` exceptional divisors and preserves all
hyperbolic periodic orbits avoiding the `h - 2` centers. -/
theorem blowup_unbounded_hyperbolic
    (T2 : RealAnalyticSurface) (h : ℕ) (S : RealAnalyticSurface)
    (hNonor : IsStandardBlowup T2 h S)
    (F : AnalyticVectorFieldFamily T2.toRealAnalyticManifold T2)
    (hF_unb : ∀ N : ℕ, ∃ p : T2.carrier,
      (N : ℕ∞) ≤ {O : Set T2.carrier | IsHyperbolicPeriodicOrbit (F.eval p) O}.encard) :
    ∃ FS : AnalyticVectorFieldFamily T2.toRealAnalyticManifold S,
      ∀ N : ℕ, ∃ p : T2.carrier,
        (N : ℕ∞) ≤ {O : Set S.carrier | IsHyperbolicPeriodicOrbit (FS.eval p) O}.encard := by
  obtain ⟨hh, _, eT, π, hπ_cont, heT, ⟨inv, hinv_cont, hπ_inv, hinv_π, hπ_an, hinv_an⟩, hcharts⟩ := hNonor
  let B : Set T2.carrier :=
    {p | ∃ j : Fin (h - 2),
      eT p = (((blowupCenter h j).1 : AddCircle (2 * Real.pi)),
              ((blowupCenter h j).2 : AddCircle (2 * Real.pi)))}
  have hB_fin : B.Finite := by
    have heq : B = Set.range (fun j : Fin (h - 2) =>
        eT.symm (((blowupCenter h j).1 : AddCircle (2 * Real.pi)),
                 ((blowupCenter h j).2 : AddCircle (2 * Real.pi)))) := by
      ext p; simp only [B, mem_setOf_eq, mem_range]
      exact ⟨fun ⟨j, hj⟩ => ⟨j, by rw [← hj, eT.symm_apply_apply]⟩, fun ⟨j, hj⟩ => ⟨j, by rw [← hj, eT.apply_symm_apply]⟩⟩
    rw [heq]; exact Set.finite_range _
  have hB_open_compl : IsOpen Bᶜ := hB_fin.isClosed.isOpen_compl
  -- Global `2π`-periodic vector field `Fglob α (a, t, x)` for `F`:
  let Fglob : T2.idx → (Fin 2 → ℝ) × (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun α p =>
    let q := projT T2 eT (p.2 0, p.2 1)
    let hcov : ∃ j : T2.idx, q ∈ T2.dom j := Set.mem_iUnion.mp (by rw [T2.cover]; exact mem_univ q)
    F.localVec α (Classical.choose hcov) (p.1, T2.toFun (Classical.choose hcov) q)
  have hFglob_eq : ∀ (α j : T2.idx) (a u : Fin 2 → ℝ), a ∈ T2.target α → u ∈ T2.target j →
      Fglob α (a, u) = F.localVec α j (a, u) := by
    intro α j a u ha hu
    unfold Fglob
    have hq : projT T2 eT (u 0, u 1) = T2.invFun j u := by
      change eT.symm ((u 0 : AddCircle (2 * Real.pi)), (u 1 : AddCircle (2 * Real.pi))) = _
      rw [← heT j u hu, eT.symm_apply_apply]
    set hcov : ∃ j' : T2.idx, projT T2 eT (u 0, u 1) ∈ T2.dom j' :=
      Set.mem_iUnion.mp (by rw [T2.cover]; exact mem_univ _)
    have htm : u ∈ T2.transDom j (Classical.choose hcov) :=
      ⟨hu, by change T2.invFun j u ∈ T2.dom _; rw [← hq]; exact Classical.choose_spec hcov⟩
    have hsc := F.surface_compat α j (Classical.choose hcov) a u ha htm
    rw [standardTorus2_fderiv_trans heT j _ htm, ContinuousLinearMap.id_apply] at hsc
    unfold RealAnalyticManifold.trans at hsc; rw [← hq] at hsc
    exact hsc
  have hFglob_per : ∀ (α : T2.idx) (a u : Fin 2 → ℝ) (k₁ k₂ : ℤ),
      Fglob α (a, ![u 0 + (k₁ : ℝ) * (2 * Real.pi), u 1 + (k₂ : ℝ) * (2 * Real.pi)]) = Fglob α (a, u) := by
    intro α a u k₁ k₂
    unfold Fglob
    have hp : projT T2 eT (u 0 + (k₁ : ℝ) * (2 * Real.pi), u 1 + (k₂ : ℝ) * (2 * Real.pi)) =
        projT T2 eT (u 0, u 1) := (projT_eq_iff T2 eT _ _).mpr ⟨k₁, k₂, rfl, rfl⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hp]
  have hFglob_an : ∀ (α : T2.idx), AnalyticOnNhd ℝ (Fglob α) (T2.target α ×ˢ Set.univ) := by
    intro α ⟨a, u⟩ ⟨ha, _⟩
    obtain ⟨j, hj⟩ : ∃ j : T2.idx, projT T2 eT (u 0, u 1) ∈ T2.dom j :=
      Set.mem_iUnion.mp (by rw [T2.cover]; exact mem_univ _)
    set u₀ := T2.toFun j (projT T2 eT (u 0, u 1))
    have hu₀ : u₀ ∈ T2.target j := T2.mapsTo_toFun j hj
    have hp : projT T2 eT (u₀ 0, u₀ 1) = projT T2 eT (u 0, u 1) := by
      change eT.symm ((u₀ 0 : AddCircle (2 * Real.pi)), (u₀ 1 : AddCircle (2 * Real.pi))) = _
      rw [← heT j _ hu₀, eT.symm_apply_apply]; dsimp only [u₀]; exact T2.left_inv j hj
    obtain ⟨k₁, k₂, hk₁, hk₂⟩ := (projT_eq_iff T2 eT _ _).mp hp
    dsimp only at hk₁ hk₂
    have hu_shift : u + ![(k₁ : ℝ) * (2 * Real.pi), (k₂ : ℝ) * (2 * Real.pi)] = u₀ := by
      ext idx; fin_cases idx <;> simp [hk₁, hk₂]
    have hev : Fglob α =ᶠ[𝓝 (a, u)] fun p => F.localVec α j (p.1, p.2 + ![(k₁ : ℝ) * (2 * Real.pi), (k₂ : ℝ) * (2 * Real.pi)]) := by
      have hopen : IsOpen (T2.target α ×ˢ ((fun w : Fin 2 → ℝ => w + ![(k₁ : ℝ) * (2 * Real.pi), (k₂ : ℝ) * (2 * Real.pi)]) ⁻¹' T2.target j)) :=
        (T2.target_open α).prod ((T2.target_open j).preimage (continuous_id.add continuous_const))
      filter_upwards [hopen.mem_nhds ⟨ha, by change u + _ ∈ T2.target j; rw [hu_shift]; exact hu₀⟩] with ⟨b, w⟩ ⟨hb, hw⟩
      rw [← hFglob_eq α j b _ hb hw]
      have hw_eq : w + ![(k₁ : ℝ) * (2 * Real.pi), (k₂ : ℝ) * (2 * Real.pi)] =
          ![w 0 + (k₁ : ℝ) * (2 * Real.pi), w 1 + (k₂ : ℝ) * (2 * Real.pi)] := by ext idx; fin_cases idx <;> simp
      change Fglob α (b, w) = Fglob α (b, w + ![(k₁ : ℝ) * (2 * Real.pi), (k₂ : ℝ) * (2 * Real.pi)])
      rw [hw_eq, hFglob_per]
    have han_rhs : AnalyticAt ℝ (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
        F.localVec α j (p.1, p.2 + ![(k₁ : ℝ) * (2 * Real.pi), (k₂ : ℝ) * (2 * Real.pi)])) (a, u) := by
      have harg : AnalyticAt ℝ (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
          (p.1, p.2 + ![(k₁ : ℝ) * (2 * Real.pi), (k₂ : ℝ) * (2 * Real.pi)])) (a, u) :=
        ((ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)).analyticAt (a, u)).prod
          (((ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)).analyticAt (a, u)).add analyticAt_const)
      have hF_at : AnalyticAt ℝ (F.localVec α j) (a, u + ![(k₁ : ℝ) * (2 * Real.pi), (k₂ : ℝ) * (2 * Real.pi)]) :=
        hu_shift.symm ▸ F.analytic α j (a, u₀) ⟨ha, hu₀⟩
      exact AnalyticAt.comp (g := F.localVec α j) hF_at harg
    exact han_rhs.congr hev.symm
  -- Define lifted vector field `localLift` on `S = N_h`:
  let localLift : T2.idx → S.idx → (Fin 2 → ℝ) × (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun α i p =>
    if hdom : p.2 ∈ S.target i ∧ π (S.invFun i p.2) ∉ B then
      let qT := π (S.invFun i p.2)
      let hcov : ∃ j : T2.idx, qT ∈ T2.dom j := Set.mem_iUnion.mp (by rw [T2.cover]; exact mem_univ qT)
      let j := Classical.choose hcov
      let v := T2.toFun j qT
      fderiv ℝ (fun y => S.toFun i (inv (T2.invFun j y))) v
        (blowupFactor h (v 0) (v 1) • F.localVec α j (p.1, v))
    else 0
  -- Helper: on `Bᶜ`, `localLift` is independent of the choice of chart `j` of `T2`:
  have hlift_eq_out : ∀ (α : T2.idx) (i : S.idx) (j : T2.idx) (a u : Fin 2 → ℝ),
      a ∈ T2.target α → u ∈ S.target i → π (S.invFun i u) ∈ T2.dom j → π (S.invFun i u) ∉ B →
      localLift α i (a, u) =
        fderiv ℝ (fun y => S.toFun i (inv (T2.invFun j y))) (T2.toFun j (π (S.invFun i u)))
          (blowupFactor h (T2.toFun j (π (S.invFun i u)) 0) (T2.toFun j (π (S.invFun i u)) 1) •
            F.localVec α j (a, T2.toFun j (π (S.invFun i u)))) := by
    intro α i j a u ha hu hdom hnotB
    dsimp only [localLift]; rw [dif_pos ⟨hu, hnotB⟩]
    set qT := π (S.invFun i u)
    set hcov : ∃ j' : T2.idx, qT ∈ T2.dom j' := Set.mem_iUnion.mp (by rw [T2.cover]; exact mem_univ qT)
    set j₁ := Classical.choose hcov
    have hj₁ : qT ∈ T2.dom j₁ := Classical.choose_spec hcov
    set v₁ := T2.toFun j₁ qT
    set v := T2.toFun j qT
    have htm : v₁ ∈ T2.transDom j₁ j :=
      ⟨T2.mapsTo_toFun j₁ hj₁, by change T2.invFun j₁ (T2.toFun j₁ qT) ∈ T2.dom j; rw [T2.left_inv j₁ hj₁]; exact hdom⟩
    have hF_eq : F.localVec α j (a, v) = F.localVec α j₁ (a, v₁) := by
      have hsc := F.surface_compat α j₁ j a v₁ ha htm
      rw [standardTorus2_fderiv_trans heT j₁ j htm, ContinuousLinearMap.id_apply] at hsc
      unfold RealAnalyticManifold.trans at hsc; dsimp only [v₁] at hsc; rw [T2.left_inv j₁ hj₁] at hsc
      exact hsc
    have hB_eq : blowupFactor h (v 0) (v 1) = blowupFactor h (v₁ 0) (v₁ 1) := by
      obtain ⟨k₁, k₂, hev⟩ := standardTorus2_trans_local heT j₁ j htm
      have hv_eq : v = ![v₁ 0 + (k₁ : ℝ) * (2 * Real.pi), v₁ 1 + (k₂ : ℝ) * (2 * Real.pi)] := by
        have := hev.self_of_nhds; unfold RealAnalyticManifold.trans at this
        dsimp only [v₁] at this; rw [T2.left_inv j₁ hj₁] at this; exact this
      rw [hv_eq]; exact blowupFactor_add_int h (v₁ 0) (v₁ 1) k₁ k₂
    -- `fderiv (S.toFun i ∘ inv ∘ T2.invFun j₁) v₁ = fderiv (S.toFun i ∘ inv ∘ T2.invFun j) v`:
    have hd_eq : fderiv ℝ (fun y => S.toFun i (inv (T2.invFun j₁ y))) v₁ =
        fderiv ℝ (fun y => S.toFun i (inv (T2.invFun j y))) v := by
      have hopen1 : IsOpen (T2.transDom j₁ j) :=
        (T2.invFun_cont j₁).isOpen_inter_preimage (T2.target_open j₁) (T2.dom_open j)
      have hev : (fun y => S.toFun i (inv (T2.invFun j₁ y))) =ᶠ[𝓝 v₁]
          (fun y => S.toFun i (inv (T2.invFun j y))) ∘ (T2.trans j₁ j) := by
        filter_upwards [hopen1.mem_nhds htm] with y hy
        change S.toFun i (inv (T2.invFun j₁ y)) = S.toFun i (inv (T2.invFun j (T2.toFun j (T2.invFun j₁ y))))
        rw [T2.left_inv j hy.2]
      have hv_an : AnalyticAt ℝ (fun y => S.toFun i (inv (T2.invFun j y))) v :=
        hinv_an j i v ⟨⟨T2.mapsTo_toFun j hdom, by change T2.invFun j (T2.toFun j qT) ∈ Bᶜ; rw [T2.left_inv j hdom]; exact hnotB⟩,
          by change inv (T2.invFun j (T2.toFun j qT)) ∈ S.dom i; rw [T2.left_inv j hdom, hinv_π _ hnotB]; exact S.mapsTo_invFun i hu⟩
      have htrans_v : T2.trans j₁ j v₁ = v := by unfold RealAnalyticManifold.trans; dsimp only [v₁]; rw [T2.left_inv j₁ hj₁]
      have hcomp : HasFDerivAt (fun y => S.toFun i (inv (T2.invFun j₁ y)))
          ((fderiv ℝ (fun y => S.toFun i (inv (T2.invFun j y))) (T2.trans j₁ j v₁)).comp
            (fderiv ℝ (T2.trans j₁ j) v₁)) v₁ :=
        ((htrans_v.symm ▸ hv_an).differentiableAt.hasFDerivAt.comp v₁
          (T2.trans_analytic j₁ j v₁ htm).differentiableAt.hasFDerivAt).congr_of_eventuallyEq hev
      rw [standardTorus2_fderiv_trans heT j₁ j htm, ContinuousLinearMap.comp_id] at hcomp
      rw [hcomp.fderiv, htrans_v]
    rw [hF_eq, hB_eq, hd_eq]
  -- Helper: in any blow-up chart `i` (with center `j₀` and orientation `swap`), `localLift α i (a, u)` equals
  -- the explicit real analytic `realSinc` formula at EVERY `u ∈ S.target i`!
  have hlift_eq_blowup : ∀ (α : T2.idx) (i : S.idx) (j₀ : Fin (h - 2)) (swap : Bool) (a u : Fin 2 → ℝ),
      a ∈ T2.target α → u ∈ S.target i →
      (∀ v ∈ S.target i,
        eT (π (S.invFun i v)) =
          if swap then
            ((((blowupCenter h j₀).1 + v 0 * v 1 : ℝ) : AddCircle (2 * Real.pi)),
             (((blowupCenter h j₀).2 + v 0 : ℝ) : AddCircle (2 * Real.pi)))
          else
            ((((blowupCenter h j₀).1 + v 0 : ℝ) : AddCircle (2 * Real.pi)),
             (((blowupCenter h j₀).2 + v 0 * v 1 : ℝ) : AddCircle (2 * Real.pi)))) →
      let c := blowupCenter h j₀
      let t := if swap then c.1 + u 0 * u 1 else c.1 + u 0
      let x := if swap then c.2 + u 0 else c.2 + u 0 * u 1
      let X := Fglob α (a, ![t, x])
      localLift α i (a, u) =
        if swap then
          ![blowupFactor h t x * X 1, blowupFactorQuot h j₀ true (u 0) (u 1) * (X 0 - u 1 * X 1)]
        else
          ![blowupFactor h t x * X 0, blowupFactorQuot h j₀ false (u 0) (u 1) * (X 1 - u 1 * X 0)] := by
    intro α i j₀ swap a u ha hu hchart c t x X
    by_cases hB : π (S.invFun i u) ∈ B
    · -- Both sides equal `0`!
      dsimp only [localLift]; rw [dif_neg (fun h => h.2 hB)]
      have hbf0 : blowupFactor h t x = 0 := by
        rw [blowupFactor_eq_zero_iff]
        obtain ⟨k, hk⟩ := hB
        refine ⟨k, ?_⟩
        have hch := hchart u hu
        cases swap <;> simp only [Bool.false_eq_true, ↓reduceIte] at hch ⊢ <;> dsimp only [c, t, x] <;>
          exact hch.symm.trans hk
      have hq0 : blowupFactorQuot h j₀ swap (u 0) (u 1) = 0 := by
        by_cases hu0 : u 0 = 0
        · unfold blowupFactorQuot; dsimp only; rw [hu0, zero_mul, zero_mul]
        · have hmul := mul_blowupFactorQuot h j₀ swap (u 0) (u 1)
          dsimp only at hmul
          have : u 0 * blowupFactorQuot h j₀ swap (u 0) (u 1) = 0 := hmul.trans hbf0
          exact (mul_eq_zero.mp this).resolve_left hu0
      cases swap <;> simp only [Bool.false_eq_true, ↓reduceIte, hbf0, hq0, zero_mul] <;>
        (ext idx; fin_cases idx <;> simp)
    · -- `π (S.invFun i u) ∉ B`: hence `u 0 ≠ 0`! Differentiate `T2.toFun j ∘ π ∘ S.invFun i`!
      have hu0 : u 0 ≠ 0 := by
        intro h0; apply hB; refine ⟨j₀, ?_⟩
        have hch := hchart u hu; rw [h0] at hch
        cases swap <;> simpa using hch
      obtain ⟨j, hj⟩ : ∃ j : T2.idx, π (S.invFun i u) ∈ T2.dom j :=
        Set.mem_iUnion.mp (by rw [T2.cover]; exact mem_univ _)
      rw [hlift_eq_out α i j a u ha hu hj hB]
      -- Locally near `u`, `φ v := T2.toFun j (π (S.invFun i v))` equals `![t(v) + 2π k₁, x(v) + 2π k₂]`:
      let φ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun v => T2.toFun j (π (S.invFun i v))
      let ψ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y => S.toFun i (inv (T2.invFun j y))
      have hopen_φ : IsOpen (S.target i ∩ (fun v => π (S.invFun i v)) ⁻¹' (T2.dom j ∩ Bᶜ)) :=
        (hπ_cont.comp_continuousOn (S.invFun_cont i)).isOpen_inter_preimage (S.target_open i) ((T2.dom_open j).inter hB_open_compl)
      have hφ_an : AnalyticAt ℝ φ u := hπ_an i j u ⟨hu, hj, hB⟩
      have hψ_an : AnalyticAt ℝ ψ (φ u) :=
        hinv_an j i (φ u) ⟨⟨T2.mapsTo_toFun j hj, by change T2.invFun j (T2.toFun j (π (S.invFun i u))) ∈ Bᶜ; rw [T2.left_inv j hj]; exact hB⟩,
          by change inv (T2.invFun j (T2.toFun j (π (S.invFun i u)))) ∈ S.dom i; rw [T2.left_inv j hj, hinv_π _ hB]; exact S.mapsTo_invFun i hu⟩
      have hleft_id : (fun v => ψ (φ v)) =ᶠ[𝓝 u] id := by
        filter_upwards [hopen_φ.mem_nhds ⟨hu, hj, hB⟩] with v hv
        dsimp only [ψ, φ, id]
        rw [T2.left_inv j hv.2.1, hinv_π _ hv.2.2, S.right_inv i hv.1]
      have hcomp_deriv : (fderiv ℝ ψ (φ u)).comp (fderiv ℝ φ u) = ContinuousLinearMap.id ℝ (Fin 2 → ℝ) := by
        have hd := (hψ_an.differentiableAt.hasFDerivAt.comp u hφ_an.differentiableAt.hasFDerivAt).congr_of_eventuallyEq hleft_id.symm
        exact hd.unique (hasFDerivAt_id u)
      -- Compute `φ v` explicitly near `u`:
      let coord : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun v =>
        if swap then ![c.1 + v 0 * v 1, c.2 + v 0] else ![c.1 + v 0, c.2 + v 0 * v 1]
      have hmod : ∀ v ∈ S.target i ∩ (fun v => π (S.invFun i v)) ⁻¹' (T2.dom j ∩ Bᶜ),
          ∃ k₁ k₂ : ℤ, φ v 0 - coord v 0 = (k₁ : ℝ) * (2 * Real.pi) ∧
            φ v 1 - coord v 1 = (k₂ : ℝ) * (2 * Real.pi) := by
        intro v hv
        have h1 : ((φ v 0 : AddCircle (2 * Real.pi)), (φ v 1 : AddCircle (2 * Real.pi))) =
            ((coord v 0 : AddCircle (2 * Real.pi)), (coord v 1 : AddCircle (2 * Real.pi))) := by
          dsimp only [φ]
          rw [← heT j _ (T2.mapsTo_toFun j hv.2.1), T2.left_inv j hv.2.1, hchart v hv.1]
          cases swap <;> simp [coord, c]
        obtain ⟨k₁, hk₁⟩ := (modTwoPi_eq_iff_addCircle _ _).mp (congrArg Prod.fst h1)
        obtain ⟨k₂, hk₂⟩ := (modTwoPi_eq_iff_addCircle _ _).mp (congrArg Prod.snd h1)
        exact ⟨k₁, k₂, by linarith, by linarith⟩
      obtain ⟨k₁, k₂, hk₁, hk₂⟩ := hmod u ⟨hu, hj, hB⟩
      have hcoord_cont : Continuous coord := by
        cases swap <;> simp only [coord, Bool.false_eq_true, ↓reduceIte] <;>
          (rw [continuous_pi_iff]; intro idx; fin_cases idx)
        · exact continuous_const.add (continuous_apply 0)
        · exact continuous_const.add ((continuous_apply 0).mul (continuous_apply 1))
        · exact continuous_const.add ((continuous_apply 0).mul (continuous_apply 1))
        · exact continuous_const.add (continuous_apply 0)
      have hev_φ : φ =ᶠ[𝓝 u] fun v => coord v + ![(k₁ : ℝ) * (2 * Real.pi), (k₂ : ℝ) * (2 * Real.pi)] := by
        have hc0 : ContinuousAt (fun v => φ v 0 - coord v 0) u :=
          ((continuous_apply 0).continuousAt.comp hφ_an.continuousAt).sub ((continuous_apply 0).continuousAt.comp hcoord_cont.continuousAt)
        have hc1 : ContinuousAt (fun v => φ v 1 - coord v 1) u :=
          ((continuous_apply 1).continuousAt.comp hφ_an.continuousAt).sub ((continuous_apply 1).continuousAt.comp hcoord_cont.continuousAt)
        have h0 := Metric.tendsto_nhds.mp hc0.tendsto Real.pi Real.pi_pos
        have h1 := Metric.tendsto_nhds.mp hc1.tendsto Real.pi Real.pi_pos
        filter_upwards [hopen_φ.mem_nhds ⟨hu, hj, hB⟩, h0, h1] with v hv hv0 hv1
        rw [Real.dist_eq, hk₁] at hv0; rw [Real.dist_eq, hk₂] at hv1
        obtain ⟨m₁, m₂, hm₁, hm₂⟩ := hmod v hv
        rw [hm₁] at hv0; rw [hm₂] at hv1
        have hm1_eq : m₁ = k₁ := by
          have : (m₁ : ℝ) * (2 * Real.pi) - (k₁ : ℝ) * (2 * Real.pi) = ((m₁ - k₁ : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
          rw [this, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hv0
          exact int_eq_of_abs_sub_lt_one (by nlinarith [Real.pi_pos])
        have hm2_eq : m₂ = k₂ := by
          have : (m₂ : ℝ) * (2 * Real.pi) - (k₂ : ℝ) * (2 * Real.pi) = ((m₂ - k₂ : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
          rw [this, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hv1
          exact int_eq_of_abs_sub_lt_one (by nlinarith [Real.pi_pos])
        ext idx; fin_cases idx
        · simp [hm1_eq] at hm₁ ⊢; linarith
        · simp [hm2_eq] at hm₂ ⊢; linarith
      -- Relate `F.localVec α j (a, φ u) = X` and `blowupFactor h (φ u 0) (φ u 1) = blowupFactor h t x`:
      have hφu_eq : φ u = ![t + (k₁ : ℝ) * (2 * Real.pi), x + (k₂ : ℝ) * (2 * Real.pi)] := by
        have hself := hev_φ.self_of_nhds
        ext idx; fin_cases idx <;> cases swap <;> simp [coord, c, t, x] at hself ⊢
        · have h0 := congrFun hself 0; simpa using h0
        · have h0 := congrFun hself 0; simpa using h0
        · have h1 := congrFun hself 1; simpa using h1
        · have h1 := congrFun hself 1; simpa using h1
      have hBF_eq : blowupFactor h (φ u 0) (φ u 1) = blowupFactor h t x := by
        rw [hφu_eq]; exact blowupFactor_add_int h t x k₁ k₂
      have hF_eq : F.localVec α j (a, φ u) = X := by
        rw [← hFglob_eq α j a (φ u) ha (T2.mapsTo_toFun j hj), hφu_eq]
        exact hFglob_per α a ![t, x] k₁ k₂
      rw [hBF_eq, hF_eq]
      -- Compute `fderiv ℝ φ u` on the proposed RHS vector `R`: if `fderiv ℝ φ u R = blowupFactor h t x • X`,
      -- then applying `fderiv ℝ ψ (φ u)` gives `R = fderiv ℝ ψ (φ u) (blowupFactor h t x • X)`!
      have hDφ_val : ∀ v : Fin 2 → ℝ,
          fderiv ℝ φ u v =
            if swap then ![u 1 * v 0 + u 0 * v 1, v 0] else ![v 0, u 1 * v 0 + u 0 * v 1] := by
        intro v
        let L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
          { toFun := fun w => if swap then ![u 1 * w 0 + u 0 * w 1, w 0] else ![w 0, u 1 * w 0 + u 0 * w 1]
            map_add' := fun a b => by cases swap <;> (ext idx; fin_cases idx <;> simp <;> ring)
            map_smul' := fun r a => by cases swap <;> (ext idx; fin_cases idx <;> simp <;> ring)
            cont := by
              cases swap <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
                (rw [continuous_pi_iff]; intro idx; fin_cases idx)
              · exact continuous_apply 0
              · exact (continuous_const.mul (continuous_apply 0)).add (continuous_const.mul (continuous_apply 1))
              · exact (continuous_const.mul (continuous_apply 0)).add (continuous_const.mul (continuous_apply 1))
              · exact continuous_apply 0 }
        have hd_coord : HasFDerivAt coord L u := by
          have p0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).hasFDerivAt (x := u)
          have p1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).hasFDerivAt (x := u)
          have hmul : HasFDerivAt (fun w : Fin 2 → ℝ => w 0 * w 1)
              (u 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 +
               u 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) u := by
            refine (p0.mul p1).congr_fderiv ?_
            ext w; simp; ring
          have hpi : HasFDerivAt (fun w idx => coord w idx)
              (ContinuousLinearMap.pi fun idx => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) idx).comp L) u := by
            refine hasFDerivAt_pi.mpr fun idx => ?_
            cases swap <;> fin_cases idx
            · refine (p0.const_add c.1).congr_fderiv ?_; ext w; simp [L]
            · refine (hmul.const_add c.2).congr_fderiv ?_; ext w; simp [L]
            · refine (hmul.const_add c.1).congr_fderiv ?_; ext w; simp [L]
            · refine (p0.const_add c.2).congr_fderiv ?_; ext w; simp [L]
          exact hpi.congr_fderiv (by ext w idx; simp)
        have hd_φ : HasFDerivAt φ L u := (hd_coord.add_const _).congr_of_eventuallyEq hev_φ
        rw [hd_φ.fderiv]; rfl
      set R : Fin 2 → ℝ :=
        if swap then
          ![blowupFactor h t x * X 1, blowupFactorQuot h j₀ true (u 0) (u 1) * (X 0 - u 1 * X 1)]
        else
          ![blowupFactor h t x * X 0, blowupFactorQuot h j₀ false (u 0) (u 1) * (X 1 - u 1 * X 0)]
      have hDφ_R : fderiv ℝ φ u R = blowupFactor h t x • X := by
        rw [hDφ_val R]
        have hmul := mul_blowupFactorQuot h j₀ swap (u 0) (u 1)
        dsimp only at hmul
        cases swap
        · simp only [Bool.false_eq_true, ↓reduceIte] at hmul ⊢
          ext idx; fin_cases idx
          · simp [R]
          · dsimp only [R, t, x, c]
            simp only [Bool.false_eq_true, ↓reduceIte, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
              Pi.smul_apply, smul_eq_mul]
            have h1 : u 0 * (blowupFactorQuot h j₀ false (u 0) (u 1) * (X 1 - u 1 * X 0)) =
                (u 0 * blowupFactorQuot h j₀ false (u 0) (u 1)) * (X 1 - u 1 * X 0) := by ring
            rw [h1, hmul]; ring
        · simp only [↓reduceIte] at hmul ⊢
          ext idx; fin_cases idx
          · dsimp only [R, t, x, c]
            simp only [↓reduceIte, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one,
              Pi.smul_apply, smul_eq_mul]
            have h1 : u 0 * (blowupFactorQuot h j₀ true (u 0) (u 1) * (X 0 - u 1 * X 1)) =
                (u 0 * blowupFactorQuot h j₀ true (u 0) (u 1)) * (X 0 - u 1 * X 1) := by ring
            rw [h1, hmul]; ring
          · simp [R]
      calc fderiv ℝ ψ (φ u) (blowupFactor h t x • X)
          = fderiv ℝ ψ (φ u) (fderiv ℝ φ u R) := by rw [hDφ_R]
        _ = ((fderiv ℝ ψ (φ u)).comp (fderiv ℝ φ u)) R := rfl
        _ = R := by rw [hcomp_deriv]; rfl
  -- Build `FS : AnalyticVectorFieldFamily T2.toRealAnalyticManifold S`:
  let FS : AnalyticVectorFieldFamily T2.toRealAnalyticManifold S :=
    { localVec := localLift
      analytic := fun α i ⟨a, u⟩ ⟨ha, hu⟩ => by
        by_cases hB_chart : ∃ q ∈ S.dom i, π q ∈ B
        · -- Blow-up chart: globally agrees on `T2.target α ×ˢ S.target i` with the `realSinc` formula!
          obtain ⟨q, hq, hqB⟩ := hB_chart
          obtain ⟨j₀, swap, hchart⟩ := hcharts i q hq hqB
          let G : (Fin 2 → ℝ) × (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun p =>
            let c := blowupCenter h j₀
            let t := if swap then c.1 + p.2 0 * p.2 1 else c.1 + p.2 0
            let x := if swap then c.2 + p.2 0 else c.2 + p.2 0 * p.2 1
            let X := Fglob α (p.1, ![t, x])
            if swap then
              ![blowupFactor h t x * X 1, blowupFactorQuot h j₀ true (p.2 0) (p.2 1) * (X 0 - p.2 1 * X 1)]
            else
              ![blowupFactor h t x * X 0, blowupFactorQuot h j₀ false (p.2 0) (p.2 1) * (X 1 - p.2 1 * X 0)]
          have hev : localLift α i =ᶠ[𝓝 (a, u)] G := by
            filter_upwards [((T2.target_open α).prod (S.target_open i)).mem_nhds ⟨ha, hu⟩] with ⟨b, v⟩ ⟨hb, hv⟩
            exact hlift_eq_blowup α i j₀ swap b v hb hv hchart
          have hG_an : AnalyticAt ℝ G (a, u) := by
            have hfst : AnalyticAt ℝ (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => p.1) (a, u) :=
              (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)).analyticAt _
            have hsnd : AnalyticAt ℝ (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => p.2) (a, u) :=
              (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)).analyticAt _
            have hs : AnalyticAt ℝ (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => p.2 0) (a, u) :=
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).analyticAt _).comp hsnd
            have hw : AnalyticAt ℝ (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => p.2 1) (a, u) :=
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).analyticAt _).comp hsnd
            have hQ : AnalyticAt ℝ (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
                blowupFactorQuot h j₀ swap (p.2 0) (p.2 1)) (a, u) :=
              AnalyticAt.comp (g := fun q : Fin 2 → ℝ => blowupFactorQuot h j₀ swap (q 0) (q 1))
                (blowupFactorQuot_analyticOn h j₀ swap u (mem_univ _)) hsnd
            cases swap
            · let tx : (Fin 2 → ℝ) × (Fin 2 → ℝ) → Fin 2 → ℝ :=
                fun p => ![(blowupCenter h j₀).1 + p.2 0, (blowupCenter h j₀).2 + p.2 0 * p.2 1]
              have htx : AnalyticAt ℝ tx (a, u) :=
                analyticAt_fin2 (analyticAt_const.add hs) (analyticAt_const.add (hs.mul hw))
              have hBF : AnalyticAt ℝ (fun p => blowupFactor h (tx p 0) (tx p 1)) (a, u) :=
                AnalyticAt.comp (g := fun q : Fin 2 → ℝ => blowupFactor h (q 0) (q 1))
                  (blowupFactor_analyticOn h (tx (a, u)) (mem_univ _)) htx
              have hX : AnalyticAt ℝ (fun p => Fglob α (p.1, tx p)) (a, u) :=
                AnalyticAt.comp (g := Fglob α) (hFglob_an α (a, tx (a, u)) ⟨ha, mem_univ _⟩) (hfst.prod htx)
              have hX0 : AnalyticAt ℝ (fun p => Fglob α (p.1, tx p) 0) (a, u) :=
                ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).analyticAt _).comp hX
              have hX1 : AnalyticAt ℝ (fun p => Fglob α (p.1, tx p) 1) (a, u) :=
                ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).analyticAt _).comp hX
              exact analyticAt_fin2 (hBF.mul hX0) (hQ.mul (hX1.sub (hw.mul hX0)))
            · let tx : (Fin 2 → ℝ) × (Fin 2 → ℝ) → Fin 2 → ℝ :=
                fun p => ![(blowupCenter h j₀).1 + p.2 0 * p.2 1, (blowupCenter h j₀).2 + p.2 0]
              have htx : AnalyticAt ℝ tx (a, u) :=
                analyticAt_fin2 (analyticAt_const.add (hs.mul hw)) (analyticAt_const.add hs)
              have hBF : AnalyticAt ℝ (fun p => blowupFactor h (tx p 0) (tx p 1)) (a, u) :=
                AnalyticAt.comp (g := fun q : Fin 2 → ℝ => blowupFactor h (q 0) (q 1))
                  (blowupFactor_analyticOn h (tx (a, u)) (mem_univ _)) htx
              have hX : AnalyticAt ℝ (fun p => Fglob α (p.1, tx p)) (a, u) :=
                AnalyticAt.comp (g := Fglob α) (hFglob_an α (a, tx (a, u)) ⟨ha, mem_univ _⟩) (hfst.prod htx)
              have hX0 : AnalyticAt ℝ (fun p => Fglob α (p.1, tx p) 0) (a, u) :=
                ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).analyticAt _).comp hX
              have hX1 : AnalyticAt ℝ (fun p => Fglob α (p.1, tx p) 1) (a, u) :=
                ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).analyticAt _).comp hX
              exact analyticAt_fin2 (hBF.mul hX1) (hQ.mul (hX0.sub (hw.mul hX1)))
          exact hG_an.congr hev.symm
        · -- Unblown chart (`π (S.invFun i u) ∉ B`): analytic pullback via `inv`:
          push Not at hB_chart
          have hnotB : π (S.invFun i u) ∉ B := hB_chart _ (S.mapsTo_invFun i hu)
          obtain ⟨j, hj⟩ : ∃ j : T2.idx, π (S.invFun i u) ∈ T2.dom j :=
            Set.mem_iUnion.mp (by rw [T2.cover]; exact mem_univ _)
          let φ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun v => T2.toFun j (π (S.invFun i v))
          let ψ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y => S.toFun i (inv (T2.invFun j y))
          have hopen_u : IsOpen (S.target i ∩ (fun v => π (S.invFun i v)) ⁻¹' (T2.dom j ∩ Bᶜ)) :=
            (hπ_cont.comp_continuousOn (S.invFun_cont i)).isOpen_inter_preimage (S.target_open i) ((T2.dom_open j).inter hB_open_compl)
          let G : (Fin 2 → ℝ) × (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun p =>
            fderiv ℝ ψ (φ p.2) (blowupFactor h (φ p.2 0) (φ p.2 1) • F.localVec α j (p.1, φ p.2))
          have hev : localLift α i =ᶠ[𝓝 (a, u)] G := by
            filter_upwards [((T2.target_open α).prod hopen_u).mem_nhds ⟨ha, hu, hj, hnotB⟩] with ⟨b, v⟩ ⟨hb, hv, hvj, hvB⟩
            exact hlift_eq_out α i j b v hb hv hvj hvB
          have hG_an : AnalyticAt ℝ G (a, u) := by
            have hfst : AnalyticAt ℝ (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => p.1) (a, u) :=
              (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)).analyticAt _
            have hsnd : AnalyticAt ℝ (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => p.2) (a, u) :=
              (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)).analyticAt _
            have hφ_an : AnalyticAt ℝ (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => φ p.2) (a, u) :=
              AnalyticAt.comp (g := φ) (hπ_an i j u ⟨hu, hj, hnotB⟩) hsnd
            have hψ_an : AnalyticAt ℝ ψ (φ u) :=
              hinv_an j i (φ u) ⟨⟨T2.mapsTo_toFun j hj, by change T2.invFun j (T2.toFun j (π (S.invFun i u))) ∈ Bᶜ; rw [T2.left_inv j hj]; exact hnotB⟩,
                by change inv (T2.invFun j (T2.toFun j (π (S.invFun i u)))) ∈ S.dom i; rw [T2.left_inv j hj, hinv_π _ hnotB]; exact S.mapsTo_invFun i hu⟩
            have hDψ : AnalyticAt ℝ (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => fderiv ℝ ψ (φ p.2)) (a, u) :=
              AnalyticAt.comp (g := fderiv ℝ ψ) hψ_an.fderiv hφ_an
            have hBF : AnalyticAt ℝ (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => blowupFactor h (φ p.2 0) (φ p.2 1)) (a, u) :=
              AnalyticAt.comp (g := fun q : Fin 2 → ℝ => blowupFactor h (q 0) (q 1))
                (blowupFactor_analyticOn h (φ u) (mem_univ _)) hφ_an
            have hFp : AnalyticAt ℝ (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => F.localVec α j (p.1, φ p.2)) (a, u) :=
              AnalyticAt.comp (g := F.localVec α j)
                (F.analytic α j (a, φ u) ⟨ha, T2.mapsTo_toFun j hj⟩) (hfst.prod hφ_an)
            exact analyticAt_clm2_apply hDψ (hBF.smul hFp)
          exact hG_an.congr hev.symm
      param_compat := fun α β i a x ha hx => by
        by_cases hB : π (S.invFun i x) ∈ B
        · dsimp only [localLift]; rw [dif_neg (fun h => h.2 hB), dif_neg (fun h => h.2 hB)]
        · dsimp only [localLift]; rw [dif_pos ⟨hx, hB⟩, dif_pos ⟨hx, hB⟩]
          set hcov : ∃ j : T2.idx, π (S.invFun i x) ∈ T2.dom j := Set.mem_iUnion.mp (by rw [T2.cover]; exact mem_univ _)
          rw [F.param_compat α β _ a _ ha (T2.mapsTo_toFun _ (Classical.choose_spec hcov))]
      surface_compat := fun α i₁ i₂ a x ha hx => by
        have hx1 : x ∈ S.target i₁ := hx.1
        have hx2 : S.trans i₁ i₂ x ∈ S.target i₂ := S.mapsTo_toFun i₂ hx.2
        have hπ_eq : π (S.invFun i₂ (S.trans i₁ i₂ x)) = π (S.invFun i₁ x) := by
          unfold RealAnalyticManifold.trans; rw [S.left_inv i₂ hx.2]
        by_cases hB : π (S.invFun i₁ x) ∈ B
        · dsimp only [localLift]
          rw [dif_neg (fun h => h.2 (hπ_eq.symm ▸ hB)), dif_neg (fun h => h.2 hB), map_zero]
        · obtain ⟨j, hj⟩ : ∃ j : T2.idx, π (S.invFun i₁ x) ∈ T2.dom j :=
            Set.mem_iUnion.mp (by rw [T2.cover]; exact mem_univ _)
          rw [hlift_eq_out α i₂ j a (S.trans i₁ i₂ x) ha hx2 (hπ_eq.symm ▸ hj) (hπ_eq.symm ▸ hB),
              hlift_eq_out α i₁ j a x ha hx1 hj hB, hπ_eq]
          set v := T2.toFun j (π (S.invFun i₁ x))
          have hopen_v : IsOpen (T2.target j ∩ T2.invFun j ⁻¹' Bᶜ ∩ (fun y => inv (T2.invFun j y)) ⁻¹' S.dom i₁) := by
            have h1 := (T2.invFun_cont j).isOpen_inter_preimage (T2.target_open j) hB_open_compl
            exact (hinv_cont.comp ((T2.invFun_cont j).mono (fun y (hy : y ∈ T2.target j ∩ T2.invFun j ⁻¹' Bᶜ) => hy.1))
              (fun y (hy : y ∈ T2.target j ∩ T2.invFun j ⁻¹' Bᶜ) => hy.2)).isOpen_inter_preimage h1 (S.dom_open i₁)
          have hv_mem : v ∈ T2.target j ∩ T2.invFun j ⁻¹' Bᶜ ∩ (fun y => inv (T2.invFun j y)) ⁻¹' S.dom i₁ :=
            ⟨⟨T2.mapsTo_toFun j hj, by change T2.invFun j (T2.toFun j (π (S.invFun i₁ x))) ∈ Bᶜ; rw [T2.left_inv j hj]; exact hB⟩,
             by change inv (T2.invFun j (T2.toFun j (π (S.invFun i₁ x)))) ∈ S.dom i₁; rw [T2.left_inv j hj, hinv_π _ hB]; exact S.mapsTo_invFun i₁ hx1⟩
          have hev : (fun y => S.toFun i₂ (inv (T2.invFun j y))) =ᶠ[𝓝 v]
              (S.trans i₁ i₂) ∘ (fun y => S.toFun i₁ (inv (T2.invFun j y))) := by
            filter_upwards [hopen_v.mem_nhds hv_mem] with y hy
            change S.toFun i₂ (inv (T2.invFun j y)) = S.toFun i₂ (S.invFun i₁ (S.toFun i₁ (inv (T2.invFun j y))))
            rw [S.left_inv i₁ hy.2]
          have hψ1_an : AnalyticAt ℝ (fun y => S.toFun i₁ (inv (T2.invFun j y))) v := hinv_an j i₁ v hv_mem
          have hψ1_v : S.toFun i₁ (inv (T2.invFun j v)) = x := by
            dsimp only [v]; rw [T2.left_inv j hj, hinv_π _ hB, S.right_inv i₁ hx1]
          have hcomp := ((hψ1_v.symm ▸ S.trans_analytic i₁ i₂ x hx).differentiableAt.hasFDerivAt.comp v
            hψ1_an.differentiableAt.hasFDerivAt).congr_of_eventuallyEq hev
          rw [hcomp.fderiv, hψ1_v]; rfl }
  -- Now prove unbounded hyperbolic periodic orbits for `FS` on `N_h`:
  refine ⟨FS, fun N => ?_⟩
  obtain ⟨p, hp_card⟩ := hF_unb (N + hB_fin.toFinset.card)
  have hGood_card := encard_hyperbolic_disjoint_finite hB_fin N hp_card
  refine ⟨p, ?_⟩
  let XT := F.eval p
  let XS := FS.eval p
  have hXS_eq_out : ∀ (i : S.idx) (j : T2.idx) (u : Fin 2 → ℝ),
      u ∈ S.target i → π (S.invFun i u) ∈ T2.dom j → π (S.invFun i u) ∉ B →
      XS.localVec i u =
        fderiv ℝ (fun y => S.toFun i (inv (T2.invFun j y))) (T2.toFun j (π (S.invFun i u)))
          (blowupFactor h (T2.toFun j (π (S.invFun i u)) 0) (T2.toFun j (π (S.invFun i u)) 1) •
            XT.localVec j (T2.toFun j (π (S.invFun i u)))) := by
    intro i j u hu hdom hnotB
    dsimp only [XS, XT, AnalyticVectorFieldFamily.eval, FS]
    set hcov : ∃ α : T2.idx, p ∈ T2.dom α := Set.mem_iUnion.mp (by rw [T2.cover]; exact mem_univ p)
    exact hlift_eq_out (Classical.choose hcov) i j (T2.toFun (Classical.choose hcov) p) u
      (T2.mapsTo_toFun _ (Classical.choose_spec hcov)) hu hdom hnotB
  -- Lipschitz & positivity properties of `bfT2 : T2.carrier → ℝ`:
  let bfFun : (Fin 2 → ℝ) → ℝ := fun u => blowupFactor h (u 0) (u 1)
  have hbf_diff : ContDiff ℝ 1 bfFun :=
    contDiff_iff_contDiffAt.mpr fun z => ((blowupFactor_analyticOn h) z (mem_univ z)).contDiffAt.of_le le_top
  have hbf_per : ∀ (u : Fin 2 → ℝ) (k₁ k₂ : ℤ),
      bfFun ![u 0 + (k₁ : ℝ) * (2 * Real.pi), u 1 + (k₂ : ℝ) * (2 * Real.pi)] = bfFun u :=
    fun u k₁ k₂ => blowupFactor_add_int h (u 0) (u 1) k₁ k₂
  obtain ⟨L_bf, hL_bf_pos, hbf_lip⟩ :=
    torus_periodic_comp_integralCurve_lipschitz heT bfFun hbf_diff hbf_per XT
  let bfT2 : T2.carrier → ℝ := fun y => bfFun ![addCircleLift (eT y).1, addCircleLift (eT y).2]
  have hbfT2_chart : ∀ (j : T2.idx) (y : T2.carrier), y ∈ T2.dom j →
      bfT2 y = blowupFactor h (T2.toFun j y 0) (T2.toFun j y 1) := by
    intro j y hy
    have h1 : ((T2.toFun j y 0 : AddCircle (2 * Real.pi)), (T2.toFun j y 1 : AddCircle (2 * Real.pi))) =
        ((addCircleLift (eT y).1 : AddCircle (2 * Real.pi)), (addCircleLift (eT y).2 : AddCircle (2 * Real.pi))) := by
      rw [← heT j _ (T2.mapsTo_toFun j hy), T2.left_inv j hy]; ext <;> simp [addCircleLift_mk]
    obtain ⟨k₁, hk₁⟩ := (modTwoPi_eq_iff_addCircle _ _).mp (congrArg Prod.fst h1)
    obtain ⟨k₂, hk₂⟩ := (modTwoPi_eq_iff_addCircle _ _).mp (congrArg Prod.snd h1)
    simp only [bfT2, bfFun, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hk₁, hk₂, blowupFactor_add_int]
  have hbfT2_nn : ∀ y, 0 ≤ bfT2 y := fun y => blowupFactor_nonneg h _ _
  have hbfT2_pos_iff : ∀ y, 0 < bfT2 y ↔ y ∉ B := by
    intro y
    constructor
    · intro hpos ⟨j, hj⟩
      have h0 : bfT2 y = 0 := by
        dsimp only [bfT2, bfFun]; rw [blowupFactor_eq_zero_iff]
        refine ⟨j, ?_⟩
        rw [← hj]; ext <;> simp [addCircleLift_mk]
      linarith
    · intro hnotB
      refine lt_of_le_of_ne (hbfT2_nn y) (fun h0 => hnotB ?_)
      obtain ⟨j, hj⟩ := (blowupFactor_eq_zero_iff h _ _).mp h0.symm
      refine ⟨j, ?_⟩
      have heq : ((addCircleLift (eT y).1 : AddCircle (2 * Real.pi)), (addCircleLift (eT y).2 : AddCircle (2 * Real.pi))) = eT y := by
        ext <;> simp [addCircleLift_mk]
      exact heq.symm.trans hj
  have hbfT2_cont : Continuous bfT2 := by
    rw [continuous_iff_continuousAt]; intro y
    obtain ⟨j, hj⟩ : ∃ j : T2.idx, y ∈ T2.dom j := Set.mem_iUnion.mp (by rw [T2.cover]; exact mem_univ _)
    have hev : bfT2 =ᶠ[𝓝 y] fun r => bfFun (T2.toFun j r) := by
      filter_upwards [(T2.dom_open j).mem_nhds hj] with r hr; exact hbfT2_chart j r hr
    exact (hbf_diff.continuous.continuousAt.comp ((T2.toFun_cont j).continuousAt ((T2.dom_open j).mem_nhds hj))).congr hev.symm
  obtain ⟨M_bf, hM_bf_pos, hM_bf⟩ : ∃ M > 0, ∀ y, bfT2 y ≤ M := by
    obtain ⟨ymax, _, hymax⟩ := isCompact_univ.exists_isMaxOn ⟨eT.symm (0, 0), mem_univ _⟩ hbfT2_cont.continuousOn
    exact ⟨bfT2 ymax + 1, by have := hbfT2_nn ymax; linarith, fun y => by
      have hle : bfT2 y ≤ bfT2 ymax := hymax (mem_univ y)
      linarith⟩
  -- Lift each hyperbolic periodic orbit `O ⊆ Bᶜ` directly to `inv '' O` on `N_h`:
  have hlift_orbit : ∀ O : Set T2.carrier, IsHyperbolicPeriodicOrbit XT O → Disjoint O B →
      IsHyperbolicPeriodicOrbit XS (inv '' O) := by
    intro O hO hO_disj
    have hO_notB : ∀ y ∈ O, y ∉ B := fun y hy => Set.disjoint_left.mp hO_disj hy
    obtain ⟨⟨hO_per, W_T, hWT_open, hO_sub_WT, hWT_iso⟩, r, δ, hret, hr_hyp⟩ := hO
    obtain ⟨hδ_pos, δ', hδ'_pos, hδ'_le, hr_an, hr0, hr_d0, j, σ, τ, γ,
      hσ_tgt, hσ_an, hσ0_O, hdet_σ, hτ_cont, hτ_pos, hr_maps, hγ_props, hγ0_per, hγ0_range⟩ := hret
    -- Lift any integral curve `γ'` of `XT` starting in `Bᶜ` via `time_rescale_bijection` + `inv`:
    have hlift_curve : ∀ (γ' : ℝ → T2.carrier), IsIntegralCurve XT γ' → γ' 0 ∉ B →
        ∃ t_of_u : ℝ → ℝ,
          t_of_u 0 = 0 ∧ StrictMono t_of_u ∧ Continuous t_of_u ∧
          (∀ u, γ' (t_of_u u) ∉ B) ∧
          (∀ T : ℝ, (∀ s ∈ uIcc 0 T, γ' s ∉ B) → t_of_u (∫ s in (0 : ℝ)..T, (bfT2 (γ' s))⁻¹) = T) ∧
          IsIntegralCurve XS (fun u => inv (γ' (t_of_u u))) := by
      intro γ' hγ' hγ'0
      obtain ⟨t_of_u, ht0, ht_mono, ht_cont, ht_pos, ht_deriv, ht_inv⟩ :=
        time_rescale_bijection (hbfT2_cont.comp hγ'.1) (fun t => hbfT2_nn (γ' t))
          ((hbfT2_pos_iff _).mpr hγ'0) hM_bf_pos (fun t => hM_bf (γ' t))
          hL_bf_pos (fun t₁ t₂ => by simpa [Real.norm_eq_abs] using (hbf_lip γ' hγ').2 t₁ t₂)
      have hnotB : ∀ u, γ' (t_of_u u) ∉ B := fun u => (hbfT2_pos_iff _).mp (ht_pos u)
      refine ⟨t_of_u, ht0, ht_mono, ht_cont, hnotB,
        fun T hT => ht_inv T (fun s hs => (hbfT2_pos_iff _).mpr (hT s hs)), ?_⟩
      refine ⟨hinv_cont.comp_continuous (hγ'.1.comp ht_cont) hnotB, fun u i hi => ?_⟩
      obtain ⟨j', hj'⟩ : ∃ j' : T2.idx, γ' (t_of_u u) ∈ T2.dom j' :=
        Set.mem_iUnion.mp (by rw [T2.cover]; exact mem_univ _)
      have hπ_inv_u : π (S.invFun i (S.toFun i (inv (γ' (t_of_u u))))) = γ' (t_of_u u) := by
        rw [S.left_inv i hi, hπ_inv _ (hnotB u)]
      have hev : (fun s => S.toFun i (inv (γ' (t_of_u s)))) =ᶠ[𝓝 u]
          fun s => S.toFun i (inv (T2.invFun j' (T2.toFun j' (γ' (t_of_u s))))) := by
        filter_upwards [(hγ'.1.comp ht_cont).continuousAt.preimage_mem_nhds ((T2.dom_open j').mem_nhds hj')] with s hs
        have hs' : γ' (t_of_u s) ∈ T2.dom j' := hs
        rw [T2.left_inv j' hs']
      have hψ_an : AnalyticAt ℝ (fun y => S.toFun i (inv (T2.invFun j' y))) (T2.toFun j' (γ' (t_of_u u))) :=
        hinv_an j' i _ ⟨⟨T2.mapsTo_toFun j' hj', by change T2.invFun j' (T2.toFun j' (γ' (t_of_u u))) ∈ Bᶜ; rw [T2.left_inv j' hj']; exact hnotB u⟩,
          by change inv (T2.invFun j' (T2.toFun j' (γ' (t_of_u u)))) ∈ S.dom i; rw [T2.left_inv j' hj']; exact hi⟩
      have hd_T : HasDerivAt (fun s => T2.toFun j' (γ' (t_of_u s)))
          (bfT2 (γ' (t_of_u u)) • XT.localVec j' (T2.toFun j' (γ' (t_of_u u)))) u := by
        simpa [Function.comp_def] using (hγ'.2 (t_of_u u) j' hj').scomp u (ht_deriv u)
      have hd_S := (hψ_an.differentiableAt.hasFDerivAt.comp_hasDerivAt u hd_T).congr_of_eventuallyEq hev
      rw [hXS_eq_out i j' _ (S.mapsTo_toFun i hi) (hπ_inv_u.symm ▸ hj') (hπ_inv_u.symm ▸ hnotB u),
        hπ_inv_u, ← hbfT2_chart j' _ hj']
      exact hd_S
    -- Lift `γ 0`:
    obtain ⟨t_of_u0, ht0_0, ht0_mono, ht0_cont, _, ht0_inv, hγS0_ic⟩ :=
      hlift_curve (γ 0) (hγ_props 0 ⟨neg_lt_zero.mpr hδ'_pos, hδ'_pos⟩).1
        (by rw [(hγ_props 0 ⟨neg_lt_zero.mpr hδ'_pos, hδ'_pos⟩).2.1]; exact hO_notB _ hσ0_O)
    let γS0 : ℝ → S.carrier := fun u => inv (γ 0 (t_of_u0 u))
    set U1 : ℝ := ∫ s in (0 : ℝ)..(τ 0), (bfT2 (γ 0 s))⁻¹
    have hT0_pos : 0 < τ 0 := hτ_pos 0 ⟨neg_lt_zero.mpr hδ'_pos, hδ'_pos⟩
    have hU1_pos : 0 < U1 := by
      have hcont_f : ContinuousOn (fun s => (bfT2 (γ 0 s))⁻¹) (Icc 0 (τ 0)) :=
        (hbfT2_cont.comp (hγ_props 0 ⟨neg_lt_zero.mpr hδ'_pos, hδ'_pos⟩).1.1).continuousOn.inv₀
          (fun s _ => ne_of_gt ((hbfT2_pos_iff _).mpr (hO_notB _ (hγ0_range ▸ ⟨s, rfl⟩))))
      have hle : (∫ _ in (0 : ℝ)..(τ 0), (M_bf : ℝ)⁻¹) ≤ U1 :=
        intervalIntegral.integral_mono_on (le_of_lt hT0_pos) intervalIntegrable_const
          (hcont_f.intervalIntegrable_of_Icc (le_of_lt hT0_pos))
          (fun s _ => inv_anti₀ ((hbfT2_pos_iff _).mpr (hO_notB _ (hγ0_range ▸ ⟨s, rfl⟩))) (hM_bf _))
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
      linarith [mul_pos hT0_pos (inv_pos.mpr hM_bf_pos)]
    have hγS0_per : Function.Periodic γS0 U1 := by
      have hsh := isIntegralCurve_shift hγS0_ic U1
      have h0 : γS0 (0 + U1) = γS0 0 := by
        rw [zero_add]; dsimp only [γS0]
        rw [ht0_0, ht0_inv (τ 0) (fun s _ => hO_notB _ (hγ0_range ▸ ⟨s, rfl⟩)),
          (hγ_props 0 ⟨neg_lt_zero.mpr hδ'_pos, hδ'_pos⟩).2.2.1, hr0,
          (hγ_props 0 ⟨neg_lt_zero.mpr hδ'_pos, hδ'_pos⟩).2.1]
      intro u; exact congrFun (integralCurve_unique hsh hγS0_ic h0) u
    have hγS0_range : Set.range γS0 = inv '' O := by
      rw [← hγ0_range]; ext q; constructor
      · rintro ⟨u, rfl⟩; exact ⟨γ 0 (t_of_u0 u), ⟨t_of_u0 u, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
        exact ⟨∫ s in (0 : ℝ)..t, (bfT2 (γ 0 s))⁻¹,
          by dsimp only [γS0]; rw [ht0_inv t (fun s _ => hO_notB _ (hγ0_range ▸ ⟨s, rfl⟩))]⟩
    have hO_S_per : IsPeriodicOrbit XS (inv '' O) := by
      refine ⟨γS0, U1, hU1_pos, hγS0_per, ?_, hγS0_ic, hγS0_range⟩
      obtain ⟨γ', _, _, _, ⟨a, b, hab⟩, _, hrg⟩ := hO_per
      have hy1 : inv (γ' a) ∈ Set.range γS0 := hγS0_range ▸ ⟨γ' a, hrg ▸ ⟨a, rfl⟩, rfl⟩
      have hy2 : inv (γ' b) ∈ Set.range γS0 := hγS0_range ▸ ⟨γ' b, hrg ▸ ⟨b, rfl⟩, rfl⟩
      obtain ⟨u₁, hu₁⟩ := hy1; obtain ⟨u₂, hu₂⟩ := hy2
      refine ⟨u₁, u₂, fun heq => hab ?_⟩
      have h1 : inv (γ' a) = inv (γ' b) := hu₁.symm.trans (heq.trans hu₂)
      rw [← hπ_inv (γ' a) (hO_notB _ (hrg ▸ ⟨a, rfl⟩)), h1, hπ_inv (γ' b) (hO_notB _ (hrg ▸ ⟨b, rfl⟩))]
    -- Isolation of `inv '' O` inside `π⁻¹(W_T ∩ Bᶜ)`:
    have hO_S_iso : IsIsolatedPeriodicOrbit XS (inv '' O) := by
      refine ⟨hO_S_per, π ⁻¹' (W_T ∩ Bᶜ), (hWT_open.inter hB_open_compl).preimage hπ_cont, ?_, ?_⟩
      · rintro _ ⟨y, hy, rfl⟩; rw [mem_preimage, hπ_inv y (hO_notB y hy)]; exact ⟨hO_sub_WT hy, hO_notB y hy⟩
      · intro O' hO' hsub'
        obtain ⟨η, T', hT', hper', ⟨a, b, hab⟩, hη_ic, rfl⟩ := hO'
        -- Project `π ∘ η` back to a periodic orbit of `XT` in `W_T`:
        let c : ℝ → ℝ := fun u => bfT2 (π (η u))
        have hc_cont : Continuous c := hbfT2_cont.comp (hπ_cont.comp hη_ic.1)
        have hc_pos : ∀ u, 0 < c u := fun u => (hbfT2_pos_iff _).mpr (hsub' ⟨u, rfl⟩).2
        have hc_per : Function.Periodic c T' := fun u => by dsimp only [c]; rw [hper' u]
        obtain ⟨m_c, hm_c_pos, hm_c⟩ : ∃ m > 0, ∀ u, m ≤ c u := by
          obtain ⟨umin, _, humin⟩ := isCompact_Icc.exists_isMinOn ⟨0, ⟨le_rfl, le_of_lt hT'⟩⟩ hc_cont.continuousOn
          refine ⟨c umin, hc_pos umin, fun u => ?_⟩
          set k : ℤ := ⌊u / T'⌋
          have hred : c u = c (u - (k : ℝ) * T') := by
            have hper_int : ∀ z : ℤ, ∀ x, c (x + (z : ℝ) * T') = c x := by
              intro z; induction z using Int.induction_on with
              | zero => intro x; simp
              | succ m ih =>
                intro x; have : x + (((m : ℤ) + 1 : ℤ) : ℝ) * T' = (x + ((m : ℤ) : ℝ) * T') + T' := by push_cast; ring
                rw [this, hc_per, ih]
              | pred m ih =>
                intro x; have h1 := hc_per (x + ((-(m : ℤ) - 1 : ℤ) : ℝ) * T')
                have h2 : x + ((-(m : ℤ) - 1 : ℤ) : ℝ) * T' + T' = x + ((-(m : ℤ) : ℤ) : ℝ) * T' := by push_cast; ring
                rw [h2, ih] at h1; exact h1.symm
            simpa [sub_eq_add_neg] using (hper_int (-k) u).symm
          rw [hred]; apply humin
          exact ⟨by have := (le_div_iff₀ hT').mp (Int.floor_le (u / T')); linarith,
                 by have := (div_lt_iff₀ hT').mp (Int.lt_floor_add_one (u / T')); linarith⟩
        let tFun : ℝ → ℝ := fun u => ∫ r in (0 : ℝ)..u, c r
        have htFun_deriv : ∀ u, HasDerivAt tFun (c u) u := fun u =>
          intervalIntegral.integral_hasDerivAt_right (hc_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 u)
            (hc_cont.stronglyMeasurableAtFilter _ _) hc_cont.continuousAt
        have htFun_mono : StrictMono tFun := strictMono_of_deriv_pos fun u => by rw [(htFun_deriv u).deriv]; exact hc_pos u
        have htFun_surj : Function.Surjective tFun := by
          intro y; set R := (|y| + 1) / m_c; have hR_pos : 0 < R := by positivity
          have hhi : y ≤ tFun R := by
            have h1 := intervalIntegral.integral_mono_on (le_of_lt hR_pos) intervalIntegrable_const
              (hc_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 R) (fun r _ => hm_c r)
            rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
            have hRm : R * m_c = |y| + 1 := by dsimp only [R]; field_simp [ne_of_gt hm_c_pos]
            rw [hRm] at h1; linarith [le_abs_self y]
          have hlo : tFun (-R) ≤ y := by
            have h1 := intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
              (hc_cont.intervalIntegrable (μ := MeasureTheory.volume) (-R) 0) (fun r _ => hm_c r)
            rw [intervalIntegral.integral_const, smul_eq_mul, zero_sub, neg_neg] at h1
            have hRm : R * m_c = |y| + 1 := by dsimp only [R]; field_simp [ne_of_gt hm_c_pos]
            rw [hRm] at h1
            have hsym : tFun (-R) = -(∫ r in (-R)..(0 : ℝ), c r) := by dsimp only [tFun]; rw [intervalIntegral.integral_symm]
            linarith [neg_abs_le y]
          obtain ⟨u, _, hu⟩ := intermediate_value_Icc (by linarith : -R ≤ R)
            (continuous_iff_continuousAt.mpr fun r => (htFun_deriv r).continuousAt).continuousOn ⟨hlo, hhi⟩
          exact ⟨u, hu⟩
        let uFun : ℝ → ℝ := (Equiv.ofBijective tFun ⟨htFun_mono.injective, htFun_surj⟩).symm
        have huFun_left : ∀ u, uFun (tFun u) = u := (Equiv.ofBijective tFun ⟨htFun_mono.injective, htFun_surj⟩).symm_apply_apply
        have huFun_right : ∀ t, tFun (uFun t) = t := (Equiv.ofBijective tFun ⟨htFun_mono.injective, htFun_surj⟩).apply_symm_apply
        have huFun_mono : StrictMono uFun := fun t₁ t₂ hlt => by
          by_contra hge; push Not at hge
          have := htFun_mono.monotone hge; rw [huFun_right, huFun_right] at this; linarith
        have huFun_cont : Continuous uFun := by
          rw [continuous_iff_continuousAt]; intro t; rw [Metric.continuousAt_iff]; intro ε hε
          set u := uFun t
          have hlo : tFun (u - ε) < t := by rw [← huFun_right t]; exact htFun_mono (by linarith)
          have hhi : t < tFun (u + ε) := by rw [← huFun_right t]; exact htFun_mono (by linarith)
          refine ⟨min (t - tFun (u - ε)) (tFun (u + ε) - t), lt_min (by linarith) (by linarith), fun t' ht' => ?_⟩
          rw [Real.dist_eq, abs_lt] at ht' ⊢
          have h1 := huFun_mono (show tFun (u - ε) < t' by linarith [min_le_left (t - tFun (u - ε)) (tFun (u + ε) - t)])
          have h2 := huFun_mono (show t' < tFun (u + ε) by linarith [min_le_right (t - tFun (u - ε)) (tFun (u + ε) - t)])
          rw [huFun_left] at h1 h2; exact ⟨by linarith, by linarith⟩
        have huFun_deriv : ∀ t, HasDerivAt uFun (c (uFun t))⁻¹ t := fun t =>
          HasDerivAt.of_local_left_inverse huFun_cont.continuousAt (htFun_deriv (uFun t))
            (ne_of_gt (hc_pos _)) (Filter.Eventually.of_forall huFun_right)
        let γ_proj : ℝ → T2.carrier := fun t => π (η (uFun t))
        have hγ_proj_ic : IsIntegralCurve XT γ_proj := by
          refine ⟨hπ_cont.comp (hη_ic.1.comp huFun_cont), fun t j' hj' => ?_⟩
          obtain ⟨i, hi⟩ : ∃ i : S.idx, η (uFun t) ∈ S.dom i := Set.mem_iUnion.mp (by rw [S.cover]; exact mem_univ _)
          set v := S.toFun i (η (uFun t))
          have hv : v ∈ S.target i := S.mapsTo_toFun i hi
          have hnotB_u : π (η (uFun t)) ∉ B := (hsub' ⟨uFun t, rfl⟩).2
          have hπv : π (S.invFun i v) = π (η (uFun t)) := by dsimp only [v]; rw [S.left_inv i hi]
          let φ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun z => T2.toFun j' (π (S.invFun i z))
          let ψ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y => S.toFun i (inv (T2.invFun j' y))
          have hφ_an : AnalyticAt ℝ φ v := hπ_an i j' v ⟨hv, by change π (S.invFun i v) ∈ T2.dom j' ∧ π (S.invFun i v) ∈ Bᶜ; rw [hπv]; exact ⟨hj', hnotB_u⟩⟩
          have hψ_an : AnalyticAt ℝ ψ (φ v) :=
            hinv_an j' i (φ v) ⟨⟨T2.mapsTo_toFun j' (hπv.symm ▸ hj'), by change T2.invFun j' (T2.toFun j' (π (S.invFun i v))) ∈ Bᶜ; rw [T2.left_inv j' (hπv.symm ▸ hj'), hπv]; exact hnotB_u⟩,
              by change inv (T2.invFun j' (T2.toFun j' (π (S.invFun i v)))) ∈ S.dom i; rw [T2.left_inv j' (hπv.symm ▸ hj'), hπv, hinv_π _ hnotB_u]; exact hi⟩
          have hright_id : (fun y => φ (ψ y)) =ᶠ[𝓝 (φ v)] id := by
            have hopen_y : IsOpen (T2.target j' ∩ T2.invFun j' ⁻¹' Bᶜ ∩ (fun y => inv (T2.invFun j' y)) ⁻¹' S.dom i) := by
              have h1 := (T2.invFun_cont j').isOpen_inter_preimage (T2.target_open j') hB_open_compl
              exact (hinv_cont.comp ((T2.invFun_cont j').mono (fun y (hy : y ∈ T2.target j' ∩ T2.invFun j' ⁻¹' Bᶜ) => hy.1))
                (fun y (hy : y ∈ T2.target j' ∩ T2.invFun j' ⁻¹' Bᶜ) => hy.2)).isOpen_inter_preimage h1 (S.dom_open i)
            filter_upwards [hopen_y.mem_nhds ⟨⟨T2.mapsTo_toFun j' (hπv.symm ▸ hj'), by change T2.invFun j' (T2.toFun j' (π (S.invFun i v))) ∈ Bᶜ; rw [T2.left_inv j' (hπv.symm ▸ hj'), hπv]; exact hnotB_u⟩,
              by change inv (T2.invFun j' (T2.toFun j' (π (S.invFun i v)))) ∈ S.dom i; rw [T2.left_inv j' (hπv.symm ▸ hj'), hπv, hinv_π _ hnotB_u]; exact hi⟩] with y hy
            dsimp only [φ, ψ, id]; rw [S.left_inv i hy.2, hπ_inv _ hy.1.2, T2.right_inv j' hy.1.1]
          have hD_comp : (fderiv ℝ φ v).comp (fderiv ℝ ψ (φ v)) = ContinuousLinearMap.id ℝ (Fin 2 → ℝ) := by
            have hψ_pt : ψ (φ v) = v := by dsimp only [ψ, φ]; rw [T2.left_inv j' (hπv.symm ▸ hj'), hπv, hinv_π _ hnotB_u]
            have hd := ((hψ_pt.symm ▸ hφ_an).differentiableAt.hasFDerivAt.comp (φ v)
              hψ_an.differentiableAt.hasFDerivAt).congr_of_eventuallyEq hright_id.symm
            rw [hψ_pt] at hd; exact hd.unique (hasFDerivAt_id (φ v))
          have hev_t : (fun s => T2.toFun j' (γ_proj s)) =ᶠ[𝓝 t] fun s => φ (S.toFun i (η (uFun s))) := by
            filter_upwards [(hη_ic.1.comp huFun_cont).continuousAt.preimage_mem_nhds ((S.dom_open i).mem_nhds hi)] with s hs
            have hs' : η (uFun s) ∈ S.dom i := hs
            dsimp only [φ, γ_proj]; rw [S.left_inv i hs']
          have hd_S : HasDerivAt (fun s => S.toFun i (η (uFun s))) ((c (uFun t))⁻¹ • XS.localVec i v) t := by
            simpa [Function.comp_def] using (hη_ic.2 (uFun t) i hi).scomp t (huFun_deriv t)
          have hd_comp := (hφ_an.differentiableAt.hasFDerivAt.comp_hasDerivAt t hd_S).congr_of_eventuallyEq hev_t
          rw [hXS_eq_out i j' v hv (hπv.symm ▸ hj') (hπv.symm ▸ hnotB_u), map_smul] at hd_comp
          change HasDerivAt _ ((c (uFun t))⁻¹ • ((fderiv ℝ φ v).comp (fderiv ℝ ψ (φ v))) _) t at hd_comp
          rw [hD_comp, ContinuousLinearMap.id_apply, smul_smul, hπv, ← hbfT2_chart j' _ hj'] at hd_comp
          have hc_eq : c (uFun t) = bfT2 (π (η (uFun t))) := rfl
          rw [hc_eq, inv_mul_cancel₀ (ne_of_gt (hc_pos (uFun t))), one_smul] at hd_comp
          exact hd_comp
        have hT_proj_pos : 0 < tFun T' := by
          have h0 : tFun 0 = 0 := by dsimp only [tFun]; exact intervalIntegral.integral_same
          rw [← h0]; exact htFun_mono hT'
        have hγ_proj_per : Function.Periodic γ_proj (tFun T') := by
          intro t
          have ht_sh : tFun (uFun t + T') = t + tFun T' := by
            have hadd := intervalIntegral.integral_add_adjacent_intervals
              (hc_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 (uFun t))
              (hc_cont.intervalIntegrable (μ := MeasureTheory.volume) (uFun t) (uFun t + T'))
            have hu_r : ∫ r in (0 : ℝ)..(uFun t), c r = t := huFun_right t
            dsimp only [tFun] at hadd ⊢; rw [← hadd, hu_r]; congr 1
            have hd : ∀ r : ℝ, HasDerivAt (fun y => ∫ x in y..(y + T'), c x) 0 r := fun r => by
              have h1 : HasDerivAt (fun y => ∫ x in (0 : ℝ)..(y + T'), c x) (c (r + T')) r := by
                simpa [Function.comp_def, mul_one] using
                  (intervalIntegral.integral_hasDerivAt_right (hc_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 (r + T'))
                    (hc_cont.stronglyMeasurableAtFilter _ _) hc_cont.continuousAt).comp r ((hasDerivAt_id r).add_const T')
              have h2 : HasDerivAt (fun y => ∫ x in (0 : ℝ)..y, c x) (c r) r :=
                intervalIntegral.integral_hasDerivAt_right (hc_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 r)
                  (hc_cont.stronglyMeasurableAtFilter _ _) hc_cont.continuousAt
              have heq : (fun y => ∫ x in y..(y + T'), c x) = fun y => (∫ x in (0 : ℝ)..(y + T'), c x) - ∫ x in (0 : ℝ)..y, c x := by
                funext y
                have hadd' := intervalIntegral.integral_add_adjacent_intervals
                  (hc_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 y)
                  (hc_cont.intervalIntegrable (μ := MeasureTheory.volume) y (y + T'))
                linarith
              rw [heq]
              have hsub : HasDerivAt (fun y => (∫ x in (0 : ℝ)..(y + T'), c x) - ∫ x in (0 : ℝ)..y, c x) (c (r + T') - c r) r := h1.sub h2
              rwa [hc_per r, sub_self] at hsub
            simpa [zero_add] using is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt) (fun r => (hd r).deriv) (uFun t) 0
          have hu_sh : uFun (t + tFun T') = uFun t + T' := by rw [← ht_sh, huFun_left]
          dsimp only [γ_proj]; rw [hu_sh, hper']
        have hγ_proj_nc : ∃ t₁ t₂, γ_proj t₁ ≠ γ_proj t₂ := by
          refine ⟨tFun a, tFun b, fun heq => hab ?_⟩
          dsimp only [γ_proj] at heq; rw [huFun_left, huFun_left] at heq
          rw [← hinv_π (η a) (hsub' ⟨a, rfl⟩).2, heq, hinv_π (η b) (hsub' ⟨b, rfl⟩).2]
        have hrange_eq : Set.range γ_proj = π '' Set.range η := by
          ext y; constructor
          · rintro ⟨t, rfl⟩; exact ⟨η (uFun t), ⟨uFun t, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨u, rfl⟩, rfl⟩; exact ⟨tFun u, by dsimp only [γ_proj]; rw [huFun_left]⟩
        have hπ_eq : π '' Set.range η = O :=
          hWT_iso (π '' Set.range η) ⟨γ_proj, tFun T', hT_proj_pos, hγ_proj_per, hγ_proj_nc, hγ_proj_ic, hrange_eq⟩
            (fun y hy => by obtain ⟨x, hx, rfl⟩ := hy; exact (hsub' hx).1)
        ext q; constructor
        · intro hq; exact ⟨π q, hπ_eq ▸ ⟨q, hq, rfl⟩, hinv_π q (hsub' hq).2⟩
        · rintro ⟨y, hy, rfl⟩
          rw [← hπ_eq] at hy; obtain ⟨q', hq', rfl⟩ := hy
          rwa [hinv_π q' (hsub' hq').2]
    -- Transverse first return for `inv '' O` on `N_h` (exact same return map `r`!):
    refine ⟨hO_S_iso, r, ?_⟩
    set q₀ : S.carrier := inv (T2.invFun j (σ 0))
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : S.idx, q₀ ∈ S.dom i₀ := Set.mem_iUnion.mp (by rw [S.cover]; exact mem_univ q₀)
    let σ_S : ℝ → Fin 2 → ℝ := fun s => S.toFun i₀ (inv (T2.invFun j (σ s)))
    have hσ0_notB : T2.invFun j (σ 0) ∉ B := hO_notB _ hσ0_O
    have hψ_an0 : AnalyticAt ℝ (fun v => S.toFun i₀ (inv (T2.invFun j v))) (σ 0) :=
      hinv_an j i₀ (σ 0) ⟨⟨hσ_tgt 0 ⟨neg_lt_zero.mpr hδ_pos, hδ_pos⟩, hσ0_notB⟩, hi₀⟩
    have hσ_S_an0 : AnalyticAt ℝ σ_S 0 := hψ_an0.comp (hσ_an 0 ⟨neg_lt_zero.mpr hδ_pos, hδ_pos⟩)
    have hσ_cont : ContinuousOn σ (Ioo (-δ) δ) := fun s hs => (hσ_an s hs).continuousAt.continuousWithinAt
    have hT2σ_cont : ContinuousOn (fun s => T2.invFun j (σ s)) (Ioo (-δ) δ) :=
      (T2.invFun_cont j).comp hσ_cont hσ_tgt
    have hopen_s : IsOpen ({s ∈ Ioo (-δ) δ | T2.invFun j (σ s) ∈ Bᶜ} ∩ (fun s => inv (T2.invFun j (σ s))) ⁻¹' S.dom i₀) := by
      have h1 := hT2σ_cont.isOpen_inter_preimage isOpen_Ioo hB_open_compl
      exact (hinv_cont.comp (hT2σ_cont.mono (fun _ (h : _ ∈ Ioo (-δ) δ ∩ (fun s => T2.invFun j (σ s)) ⁻¹' Bᶜ) => h.1))
        (fun _ (h : _ ∈ Ioo (-δ) δ ∩ (fun s => T2.invFun j (σ s)) ⁻¹' Bᶜ) => h.2)).isOpen_inter_preimage h1 (S.dom_open i₀)
    obtain ⟨δ_S, hδS_pos, hδS_mem⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (hopen_s.mem_nhds ⟨⟨⟨neg_lt_zero.mpr hδ_pos, hδ_pos⟩, hσ0_notB⟩, hi₀⟩) hσ_S_an0.eventually_analyticAt)
    have hδS_le : δ_S ≤ δ := by
      by_contra hgt; push Not at hgt
      exact lt_irrefl δ (hδS_mem (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; exact hgt)).1.1.1.2
    have hσS_dom : ∀ s ∈ Ioo (-δ_S) δ_S, T2.invFun j (σ s) ∉ B ∧ inv (T2.invFun j (σ s)) ∈ S.dom i₀ := fun s hs =>
      let h := (hδS_mem (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact hs)).1
      ⟨h.1.2, h.2⟩
    have hσS_tgt : ∀ s ∈ Ioo (-δ_S) δ_S, σ_S s ∈ S.target i₀ := fun s hs => S.mapsTo_toFun i₀ (hσS_dom s hs).2
    have hσS_inv : ∀ s ∈ Ioo (-δ_S) δ_S, S.invFun i₀ (σ_S s) = inv (T2.invFun j (σ s)) := fun s hs =>
      S.left_inv i₀ (hσS_dom s hs).2
    have hσS_an : AnalyticOnNhd ℝ σ_S (Ioo (-δ_S) δ_S) := fun s hs =>
      (hδS_mem (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact hs)).2
    -- Transversality `det2 (deriv σ_S 0) (XS.localVec i₀ (σ_S 0)) ≠ 0`:
    have hdet_σS : det2 (deriv σ_S 0) (XS.localVec i₀ (σ_S 0)) ≠ 0 := by
      have hπ0 : π (S.invFun i₀ (σ_S 0)) = T2.invFun j (σ 0) := by
        rw [hσS_inv 0 ⟨neg_lt_zero.mpr hδS_pos, hδS_pos⟩, hπ_inv _ hσ0_notB]
      have hdom_j0 : π (S.invFun i₀ (σ_S 0)) ∈ T2.dom j := hπ0 ▸ T2.mapsTo_invFun j (hσ_tgt 0 ⟨neg_lt_zero.mpr hδ_pos, hδ_pos⟩)
      have hXS0 : XS.localVec i₀ (σ_S 0) =
          fderiv ℝ (fun v => S.toFun i₀ (inv (T2.invFun j v))) (σ 0)
            (blowupFactor h (σ 0 0) (σ 0 1) • XT.localVec j (σ 0)) := by
        rw [hXS_eq_out i₀ j (σ_S 0) (hσS_tgt 0 ⟨neg_lt_zero.mpr hδS_pos, hδS_pos⟩) hdom_j0 (hπ0.symm ▸ hσ0_notB),
          hπ0, T2.right_inv j (hσ_tgt 0 ⟨neg_lt_zero.mpr hδ_pos, hδ_pos⟩)]
      have hdσS : deriv σ_S 0 = fderiv ℝ (fun v => S.toFun i₀ (inv (T2.invFun j v))) (σ 0) (deriv σ 0) :=
        (hψ_an0.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 (hσ_an 0 ⟨neg_lt_zero.mpr hδ_pos, hδ_pos⟩).differentiableAt.hasDerivAt).deriv
      -- `fderiv (S.toFun i₀ ∘ inv ∘ T2.invFun j) (σ 0)` is invertible (its inverse is `fderiv (T2.toFun j ∘ π ∘ S.invFun i₀) (σ_S 0)`!):
      have hdet_ψ : (fderiv ℝ (fun v => S.toFun i₀ (inv (T2.invFun j v))) (σ 0)).toLinearMap.det ≠ 0 := by
        have hφ_an : AnalyticAt ℝ (fun z => T2.toFun j (π (S.invFun i₀ z))) (σ_S 0) :=
          hπ_an i₀ j (σ_S 0) ⟨hσS_tgt 0 ⟨neg_lt_zero.mpr hδS_pos, hδS_pos⟩,
            by change π (S.invFun i₀ (σ_S 0)) ∈ T2.dom j ∧ π (S.invFun i₀ (σ_S 0)) ∈ Bᶜ; exact ⟨hdom_j0, hπ0.symm ▸ hσ0_notB⟩⟩
        have hopen_v : IsOpen (T2.target j ∩ T2.invFun j ⁻¹' Bᶜ ∩ (fun y => inv (T2.invFun j y)) ⁻¹' S.dom i₀) := by
          have h1 := (T2.invFun_cont j).isOpen_inter_preimage (T2.target_open j) hB_open_compl
          exact (hinv_cont.comp ((T2.invFun_cont j).mono (fun y (hy : y ∈ T2.target j ∩ T2.invFun j ⁻¹' Bᶜ) => hy.1))
            (fun y (hy : y ∈ T2.target j ∩ T2.invFun j ⁻¹' Bᶜ) => hy.2)).isOpen_inter_preimage h1 (S.dom_open i₀)
        have hev : (fun v => T2.toFun j (π (S.invFun i₀ (S.toFun i₀ (inv (T2.invFun j v)))))) =ᶠ[𝓝 (σ 0)] id := by
          filter_upwards [hopen_v.mem_nhds ⟨⟨hσ_tgt 0 ⟨neg_lt_zero.mpr hδ_pos, hδ_pos⟩, hσ0_notB⟩, hi₀⟩] with v hv
          dsimp only [id]; rw [S.left_inv i₀ hv.2, hπ_inv _ hv.1.2, T2.right_inv j hv.1.1]
        have hcomp := (hφ_an.differentiableAt.hasFDerivAt.comp (σ 0)
          hψ_an0.differentiableAt.hasFDerivAt).congr_of_eventuallyEq hev.symm
        have hmul_det : ((fderiv ℝ (fun z => T2.toFun j (π (S.invFun i₀ z))) (σ_S 0)).toLinearMap *
            (fderiv ℝ (fun v => S.toFun i₀ (inv (T2.invFun j v))) (σ 0)).toLinearMap).det = 1 := by
          have h1 : (fderiv ℝ (fun z => T2.toFun j (π (S.invFun i₀ z))) (σ_S 0)).comp
              (fderiv ℝ (fun v => S.toFun i₀ (inv (T2.invFun j v))) (σ 0)) = ContinuousLinearMap.id ℝ (Fin 2 → ℝ) :=
            hcomp.unique (hasFDerivAt_id (σ 0))
          have h2 : (fderiv ℝ (fun z => T2.toFun j (π (S.invFun i₀ z))) (σ_S 0)).toLinearMap *
              (fderiv ℝ (fun v => S.toFun i₀ (inv (T2.invFun j v))) (σ 0)).toLinearMap = 1 := by
            refine LinearMap.ext fun v => ?_
            exact congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) => L v) h1
          rw [h2, map_one]
        rw [map_mul] at hmul_det
        exact right_ne_zero_of_mul (by rw [hmul_det]; exact one_ne_zero)
      have hbf_pos0 : blowupFactor h (σ 0 0) (σ 0 1) ≠ 0 := by
        have hσ0_eq : T2.toFun j (T2.invFun j (σ 0)) = σ 0 := T2.right_inv j (hσ_tgt 0 ⟨neg_lt_zero.mpr hδ_pos, hδ_pos⟩)
        have hbf_eq : bfT2 (T2.invFun j (σ 0)) = blowupFactor h (σ 0 0) (σ 0 1) := by
          rw [hbfT2_chart j _ (T2.mapsTo_invFun j (hσ_tgt 0 ⟨neg_lt_zero.mpr hδ_pos, hδ_pos⟩)), hσ0_eq]
        rw [← hbf_eq]
        exact ne_of_gt ((hbfT2_pos_iff _).mpr hσ0_notB)
      have hdet_eq := det2_linearMap_apply
        (fderiv ℝ (fun v => S.toFun i₀ (inv (T2.invFun j v))) (σ 0)).toLinearMap
        (deriv σ 0) (blowupFactor h (σ 0 0) (σ 0 1) • XT.localVec j (σ 0))
      rw [hdσS, hXS0]
      change det2 ((fderiv ℝ (fun v => S.toFun i₀ (inv (T2.invFun j v))) (σ 0)).toLinearMap (deriv σ 0))
        ((fderiv ℝ (fun v => S.toFun i₀ (inv (T2.invFun j v))) (σ 0)).toLinearMap
          (blowupFactor h (σ 0 0) (σ 0 1) • XT.localVec j (σ 0))) ≠ 0
      rw [hdet_eq]
      have hsmul : det2 (deriv σ 0) (blowupFactor h (σ 0 0) (σ 0 1) • XT.localVec j (σ 0)) =
          blowupFactor h (σ 0 0) (σ 0 1) * det2 (deriv σ 0) (XT.localVec j (σ 0)) := by
        unfold det2; simp; ring
      rw [hsmul]
      exact mul_ne_zero hdet_ψ (mul_ne_zero hbf_pos0 hdet_σ)
    -- Joint continuity + tube lemma on `[0, τ 0 + 1]`:
    have hγ_joint : ContinuousOn (fun p : ℝ × ℝ => γ p.1 p.2) (Ioo (-δ') δ' ×ˢ Ici (0 : ℝ)) := by
      refine torus_integralCurve_continuous_init heT XT (fun s hs => (hγ_props s hs).1) ?_
      exact (hT2σ_cont.mono (Ioo_subset_Ioo (neg_le_neg hδ'_le) hδ'_le)).congr fun s hs => (hγ_props s hs).2.1
    have htube : ∃ δ_stay > 0, δ_stay ≤ min δ' δ_S ∧
        ∀ s ∈ Ioo (-δ_stay) δ_stay, ∀ t ∈ Icc (0 : ℝ) (τ 0 + 1), γ s t ∉ B := by
      have hpt : ∀ t ∈ Icc (0 : ℝ) (τ 0 + 1),
          ∃ ε > 0, ∀ s ∈ Metric.ball (0 : ℝ) ε, ∀ t' ∈ Metric.ball t ε,
            s ∈ Ioo (-min δ' δ_S) (min δ' δ_S) → 0 ≤ t' → γ s t' ∉ B := by
        intro t ht
        have hc := hγ_joint (0, t) ⟨⟨neg_lt_zero.mpr hδ'_pos, hδ'_pos⟩, ht.1⟩
        have hpre := hc.preimage_mem_nhdsWithin (hB_open_compl.mem_nhds (hO_notB _ (hγ0_range ▸ ⟨t, rfl⟩)))
        rw [nhdsWithin_prod_eq] at hpre
        obtain ⟨Us, hUs, Ut, hUt, hsub⟩ := Filter.mem_prod_iff.mp hpre
        rw [nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hδ'_pos, hδ'_pos⟩)] at hUs
        obtain ⟨ε₁, hε₁_pos, hε₁⟩ := Metric.mem_nhds_iff.mp hUs
        obtain ⟨ε₂, hε₂_pos, hε₂⟩ := Metric.mem_nhdsWithin_iff.mp hUt
        exact ⟨min ε₁ ε₂, lt_min hε₁_pos hε₂_pos, fun s hs t' ht' _ ht'0 =>
          hsub (a := (s, t')) ⟨hε₁ (Metric.ball_subset_ball (min_le_left _ _) hs),
            hε₂ ⟨Metric.ball_subset_ball (min_le_right _ _) ht', ht'0⟩⟩⟩
      let Ucov : ℝ → Set ℝ := fun t => if h : t ∈ Icc (0 : ℝ) (τ 0 + 1) then Metric.ball t (Classical.choose (hpt t h)) else ∅
      obtain ⟨Fset, hFsub, hFfin, hFcov⟩ := isCompact_Icc.elim_finite_subcover_image
        (s := Icc (0 : ℝ) (τ 0 + 1)) (c := Ucov)
        (fun t ht => by dsimp only [Ucov]; rw [dif_pos ht]; exact Metric.isOpen_ball)
        (fun t ht => Set.mem_biUnion ht (by dsimp only [Ucov]; rw [dif_pos ht]; exact Metric.mem_ball_self (Classical.choose_spec (hpt t ht)).1))
      let Ffin := hFfin.toFinset
      set δ_stay : ℝ := min (min δ' δ_S) (Ffin.inf' (by
        by_contra hemp
        obtain ⟨t₀, ht₀F, _⟩ := Set.mem_iUnion₂.mp (hFcov (⟨le_rfl, by linarith⟩ : (0 : ℝ) ∈ Icc 0 (τ 0 + 1)))
        exact Finset.notMem_empty t₀ ((Finset.not_nonempty_iff_eq_empty.mp hemp) ▸ (hFfin.mem_toFinset.mpr ht₀F)))
        fun t => if h : t ∈ Icc (0 : ℝ) (τ 0 + 1) then Classical.choose (hpt t h) else 1)
      have hδ_stay_pos : 0 < δ_stay := lt_min (lt_min hδ'_pos hδS_pos) (by
        rw [Finset.lt_inf'_iff]; intro t ht
        have hti := hFsub (hFfin.mem_toFinset.mp ht); rw [dif_pos hti]; exact (Classical.choose_spec (hpt t hti)).1)
      refine ⟨δ_stay, hδ_stay_pos, min_le_left _ _, fun s hs t ht => ?_⟩
      obtain ⟨t₀, ht₀F, htt₀⟩ := Set.mem_iUnion₂.mp (hFcov ht)
      have ht₀I := hFsub ht₀F; dsimp only [Ucov] at htt₀; rw [dif_pos ht₀I] at htt₀
      have hle_t₀ : δ_stay ≤ Classical.choose (hpt t₀ ht₀I) :=
        le_trans (min_le_right _ _) (by
          have := Finset.inf'_le (f := fun t => if h : t ∈ Icc (0 : ℝ) (τ 0 + 1) then Classical.choose (hpt t h) else 1) (hFfin.mem_toFinset.mpr ht₀F)
          rwa [dif_pos ht₀I] at this)
      have hs_b : s ∈ Metric.ball (0 : ℝ) (Classical.choose (hpt t₀ ht₀I)) := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hs_m : s ∈ Ioo (-min δ' δ_S) (min δ' δ_S) :=
        ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
      exact (Classical.choose_spec (hpt t₀ ht₀I)).2 s hs_b t htt₀ hs_m ht.1
    obtain ⟨δ_stay, hδstay_pos, hδstay_le, hstay⟩ := htube
    obtain ⟨δ_τ, hδτ_pos, hδτ⟩ := Metric.continuousWithinAt_iff.mp (hτ_cont 0 ⟨neg_lt_zero.mpr hδ'_pos, hδ'_pos⟩) 1 zero_lt_one
    obtain ⟨δ_r, hδr_pos, hδr⟩ := Metric.continuousAt_iff.mp (hr_an 0 ⟨neg_lt_zero.mpr hδ'_pos, hδ'_pos⟩).continuousAt δ_S hδS_pos
    set δ'' : ℝ := min (min δ_stay δ_τ) δ_r
    have hδ''_pos : 0 < δ'' := lt_min (lt_min hδstay_pos hδτ_pos) hδr_pos
    have hδ''_le_stay : δ'' ≤ δ_stay := le_trans (min_le_left _ _) (min_le_left _ _)
    have hδ''_le_δ' : δ'' ≤ δ' := le_trans hδ''_le_stay (le_trans hδstay_le (min_le_left _ _))
    have hδ''_le_S : δ'' ≤ δ_S := le_trans hδ''_le_stay (le_trans hδstay_le (min_le_right _ _))
    have hτ_mem : ∀ s ∈ Ioo (-δ'') δ'', τ s ∈ Icc (0 : ℝ) (τ 0 + 1) := by
      intro s hs
      have hs' : s ∈ Ioo (-δ') δ' := ⟨lt_of_le_of_lt (neg_le_neg hδ''_le_δ') hs.1, lt_of_lt_of_le hs.2 hδ''_le_δ'⟩
      have hdt := hδτ hs' (by rw [Real.dist_eq, sub_zero, abs_lt]; exact
        ⟨lt_of_le_of_lt (neg_le_neg (le_trans (min_le_left _ _) (min_le_right _ _))) hs.1,
         lt_of_lt_of_le hs.2 (le_trans (min_le_left _ _) (min_le_right _ _))⟩)
      rw [Real.dist_eq] at hdt
      exact ⟨le_of_lt (hτ_pos s hs'), by linarith [(abs_lt.mp hdt).2]⟩
    let t_fam : ℝ → ℝ → ℝ := fun s =>
      if s = 0 then t_of_u0
      else if h : s ∈ Ioo (-δ'') δ'' then
        Classical.choose (hlift_curve (γ s) (hγ_props s ⟨lt_of_le_of_lt (neg_le_neg hδ''_le_δ') h.1, lt_of_lt_of_le h.2 hδ''_le_δ'⟩).1
          (hstay s ⟨lt_of_le_of_lt (neg_le_neg hδ''_le_stay) h.1, lt_of_lt_of_le h.2 hδ''_le_stay⟩ 0 ⟨le_rfl, by linarith⟩))
      else t_of_u0
    let γS_fam : ℝ → ℝ → S.carrier := fun s u => inv (γ s (t_fam s u))
    let τ_S : ℝ → ℝ := fun s => ∫ x in (0 : ℝ)..(τ s), (bfT2 (γ s x))⁻¹
    have hτS_cont : ContinuousOn τ_S (Ioo (-δ'') δ'') := by
      intro s₀ hs₀
      set δ₀ := min (δ'' - |s₀|) (δ'' / 2)
      have hδ₀_pos : 0 < δ₀ := lt_min (by have := abs_lt.mpr hs₀; linarith) (half_pos hδ''_pos)
      have hsub_stay : Icc (s₀ - δ₀ / 2) (s₀ + δ₀ / 2) ⊆ Ioo (-δ_stay) δ_stay := by
        intro s hs
        have h1 : |s₀| + δ₀ ≤ δ'' := by linarith [min_le_left (δ'' - |s₀|) (δ'' / 2)]
        have h2a := neg_abs_le s₀; have h2b := le_abs_self s₀
        constructor <;> linarith [hs.1, hs.2, hδ''_le_stay]
      let g_inv : ℝ × ℝ → ℝ := fun p => (bfT2 (γ p.1 p.2))⁻¹
      have hg_cont : ContinuousOn g_inv (Icc (s₀ - δ₀ / 2) (s₀ + δ₀ / 2) ×ˢ Icc (0 : ℝ) (τ 0 + 1)) := by
        refine (hbfT2_cont.comp_continuousOn (hγ_joint.mono ?_)).inv₀ ?_
        · intro p hp; have hps := hsub_stay hp.1
          exact ⟨⟨lt_of_le_of_lt (neg_le_neg (le_trans hδstay_le (min_le_left _ _))) hps.1,
                  lt_of_lt_of_le hps.2 (le_trans hδstay_le (min_le_left _ _))⟩, hp.2.1⟩
        · intro p hp; exact ne_of_gt ((hbfT2_pos_iff _).mpr (hstay p.1 (hsub_stay hp.1) p.2 hp.2))
      have hcomp_box : IsCompact (Icc (s₀ - δ₀ / 2) (s₀ + δ₀ / 2) ×ˢ Icc (0 : ℝ) (τ 0 + 1)) :=
        isCompact_Icc.prod isCompact_Icc
      obtain ⟨M_inv, hM_inv⟩ : ∃ M_inv > 0, ∀ p ∈ Icc (s₀ - δ₀ / 2) (s₀ + δ₀ / 2) ×ˢ Icc (0 : ℝ) (τ 0 + 1),
          |g_inv p| ≤ M_inv := by
        obtain ⟨pmax, _, hpmax⟩ := hcomp_box.exists_isMaxOn
          ⟨(s₀, 0), ⟨⟨by linarith, by linarith⟩, ⟨le_rfl, by linarith⟩⟩⟩ hg_cont.abs
        exact ⟨|g_inv pmax| + 1, by positivity, fun p hp => by
          have hle : |g_inv p| ≤ |g_inv pmax| := hpmax hp
          linarith⟩
      have hunif := hcomp_box.uniformContinuousOn_of_continuous hg_cont
      rw [Metric.continuousWithinAt_iff]; intro ε hε
      obtain ⟨δu, hδu_pos, hδu⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / (2 * (τ 0 + 2))) (div_pos hε (by linarith))
      obtain ⟨δT, hδT_pos, hδT⟩ := Metric.continuousWithinAt_iff.mp
        ((hτ_cont.mono (Ioo_subset_Ioo (neg_le_neg hδ''_le_δ') hδ''_le_δ')) s₀ hs₀) (ε / (2 * M_inv)) (div_pos hε (by linarith [hM_inv.1]))
      refine ⟨min (min (δ₀ / 2) δu) δT, lt_min (lt_min (half_pos hδ₀_pos) hδu_pos) hδT_pos, fun s hs hdist => ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      have hs_Icc : s ∈ Icc (s₀ - δ₀ / 2) (s₀ + δ₀ / 2) := by
        have h1 : |s - s₀| < δ₀ / 2 := lt_of_lt_of_le hdist (le_trans (min_le_left _ _) (min_le_left _ _))
        exact ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩
      have hs0_Icc : s₀ ∈ Icc (s₀ - δ₀ / 2) (s₀ + δ₀ / 2) := ⟨by linarith, by linarith⟩
      have hTs := hτ_mem s hs; have hTs0 := hτ_mem s₀ hs₀
      have hcs : ContinuousOn (fun x => g_inv (s, x)) (Icc 0 (τ 0 + 1)) :=
        hg_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun x hx => ⟨hs_Icc, hx⟩)
      have hcs0 : ContinuousOn (fun x => g_inv (s₀, x)) (Icc 0 (τ 0 + 1)) :=
        hg_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun x hx => ⟨hs0_Icc, hx⟩)
      have hsplit : τ_S s - τ_S s₀ =
          ((∫ x in (0 : ℝ)..(τ s₀), g_inv (s, x)) - (∫ x in (0 : ℝ)..(τ s₀), g_inv (s₀, x))) +
          (∫ x in (τ s₀)..(τ s), g_inv (s, x)) := by
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          ((hcs.mono (Icc_subset_Icc_right hTs0.2)).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hTs0.1)
          ((hcs.mono (uIcc_subset_Icc hTs0 hTs)).intervalIntegrable (μ := MeasureTheory.volume))
        dsimp only [τ_S, g_inv]; linarith
      rw [hsplit]
      have hp1 : |(∫ x in (0 : ℝ)..(τ s₀), g_inv (s, x)) - (∫ x in (0 : ℝ)..(τ s₀), g_inv (s₀, x))| < ε / 2 := by
        rw [← intervalIntegral.integral_sub
          ((hcs.mono (Icc_subset_Icc_right hTs0.2)).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hTs0.1)
          ((hcs0.mono (Icc_subset_Icc_right hTs0.2)).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hTs0.1)]
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun x => g_inv (s, x) - g_inv (s₀, x)) (C := ε / (2 * (τ 0 + 2)))
          (a := 0) (b := τ s₀)
          (fun x hx => le_of_lt (by
            have hx' : x ∈ Icc 0 (τ s₀) := by rw [← uIcc_of_le hTs0.1]; exact uIoc_subset_uIcc hx
            have hdp : dist (s, x) (s₀, x) < δu := by
              rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_left (abs_nonneg _)]
              exact lt_of_lt_of_le hdist (le_trans (min_le_left _ _) (min_le_right _ _))
            simpa [Real.norm_eq_abs, Real.dist_eq] using hδu (s, x) ⟨hs_Icc, ⟨hx'.1, le_trans hx'.2 hTs0.2⟩⟩
              (s₀, x) ⟨hs0_Icc, ⟨hx'.1, le_trans hx'.2 hTs0.2⟩⟩ hdp))
        rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hTs0.1, mul_comm] at hle
        have hlt : τ s₀ * (ε / (2 * (τ 0 + 2))) < ε / 2 := by
          calc τ s₀ * (ε / (2 * (τ 0 + 2))) ≤ (τ 0 + 1) * (ε / (2 * (τ 0 + 2))) :=
                mul_le_mul_of_nonneg_right hTs0.2 (by positivity)
            _ < (τ 0 + 2) * (ε / (2 * (τ 0 + 2))) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
            _ = ε / 2 := by field_simp [ne_of_gt (by linarith : 0 < τ 0 + 2)]
        exact lt_of_le_of_lt hle hlt
      have hp2 : |∫ x in (τ s₀)..(τ s), g_inv (s, x)| < ε / 2 := by
        have hbd : |∫ x in (τ s₀)..(τ s), g_inv (s, x)| ≤ M_inv * |τ s - τ s₀| := by
          simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
            (f := fun x => g_inv (s, x)) (C := M_inv)
            (fun x hx => by
              rw [Real.norm_eq_abs]
              exact hM_inv.2 (s, x) ⟨hs_Icc, uIcc_subset_Icc hTs0 hTs (uIoc_subset_uIcc hx)⟩)
        have hTdist : |τ s - τ s₀| < ε / (2 * M_inv) := by
          simpa [Real.dist_eq] using hδT hs (lt_of_lt_of_le hdist (min_le_right _ _))
        have hmul : M_inv * |τ s - τ s₀| < M_inv * (ε / (2 * M_inv)) := mul_lt_mul_of_pos_left hTdist hM_inv.1
        have heq : M_inv * (ε / (2 * M_inv)) = ε / 2 := by field_simp [ne_of_gt hM_inv.1]
        linarith
      calc |((∫ x in (0 : ℝ)..(τ s₀), g_inv (s, x)) - (∫ x in (0 : ℝ)..(τ s₀), g_inv (s₀, x))) +
              ∫ x in (τ s₀)..(τ s), g_inv (s, x)|
          ≤ |(∫ x in (0 : ℝ)..(τ s₀), g_inv (s, x)) - (∫ x in (0 : ℝ)..(τ s₀), g_inv (s₀, x))| +
              |∫ x in (τ s₀)..(τ s), g_inv (s, x)| := abs_add_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add hp1 hp2
        _ = ε := add_halves ε
    refine ⟨δ_S, ⟨hδS_pos, δ'', hδ''_pos, hδ''_le_S, hr_an.mono (Ioo_subset_Ioo (neg_le_neg hδ''_le_δ') hδ''_le_δ'),
      hr0, hr_d0, i₀, σ_S, τ_S, γS_fam, hσS_tgt, hσS_an,
      by rw [hσS_inv 0 ⟨neg_lt_zero.mpr hδS_pos, hδS_pos⟩]; exact ⟨T2.invFun j (σ 0), hσ0_O, rfl⟩,
      hdet_σS, hτS_cont, ?_, ?_, ?_, ?_, ?_⟩, hr_hyp⟩
    · intro s hs
      have hs' : s ∈ Ioo (-δ') δ' := ⟨lt_of_le_of_lt (neg_le_neg hδ''_le_δ') hs.1, lt_of_lt_of_le hs.2 hδ''_le_δ'⟩
      have hs_st : s ∈ Ioo (-δ_stay) δ_stay := ⟨lt_of_le_of_lt (neg_le_neg hδ''_le_stay) hs.1, lt_of_lt_of_le hs.2 hδ''_le_stay⟩
      have hTs := hτ_mem s hs; have hTpos := hτ_pos s hs'
      have hcf : ContinuousOn (fun x => (bfT2 (γ s x))⁻¹) (Icc 0 (τ s)) :=
        (hbfT2_cont.comp (hγ_props s hs').1.1).continuousOn.inv₀
          (fun x hx => ne_of_gt ((hbfT2_pos_iff _).mpr (hstay s hs_st x ⟨hx.1, le_trans hx.2 hTs.2⟩)))
      have hle := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (le_of_lt hTpos)
        intervalIntegrable_const (hcf.intervalIntegrable_of_Icc (le_of_lt hTpos))
        (fun x hx => inv_anti₀ ((hbfT2_pos_iff _).mpr (hstay s hs_st x ⟨hx.1, le_trans hx.2 hTs.2⟩)) (hM_bf _))
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
      linarith [mul_pos hTpos (inv_pos.mpr hM_bf_pos)]
    · intro s hs
      have h1 := hδr (by rw [Real.dist_eq, sub_zero, abs_lt]; exact
        ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩)
      rw [hr0, Real.dist_eq, sub_zero, abs_lt] at h1; exact h1
    · intro s hs
      have hs' : s ∈ Ioo (-δ') δ' := ⟨lt_of_le_of_lt (neg_le_neg hδ''_le_δ') hs.1, lt_of_lt_of_le hs.2 hδ''_le_δ'⟩
      have hs_st : s ∈ Ioo (-δ_stay) δ_stay := ⟨lt_of_le_of_lt (neg_le_neg hδ''_le_stay) hs.1, lt_of_lt_of_le hs.2 hδ''_le_stay⟩
      have hsS : s ∈ Ioo (-δ_S) δ_S := ⟨lt_of_le_of_lt (neg_le_neg hδ''_le_S) hs.1, lt_of_lt_of_le hs.2 hδ''_le_S⟩
      have hrsS : r s ∈ Ioo (-δ_S) δ_S := by
        have h1 := hδr (by rw [Real.dist_eq, sub_zero, abs_lt]; exact
          ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩)
        rw [hr0, Real.dist_eq, sub_zero, abs_lt] at h1; exact h1
      have hTs := hτ_mem s hs
      have hspec : t_fam s 0 = 0 ∧ StrictMono (t_fam s) ∧ Continuous (t_fam s) ∧
          (∀ u, γ s (t_fam s u) ∉ B) ∧
          (∀ T : ℝ, (∀ x ∈ uIcc 0 T, γ s x ∉ B) → t_fam s (∫ x in (0 : ℝ)..T, (bfT2 (γ s x))⁻¹) = T) ∧
          IsIntegralCurve XS (γS_fam s) := by
        by_cases hs0 : s = 0
        · subst hs0; dsimp only [t_fam, γS_fam]; rw [if_pos rfl]
          exact ⟨ht0_0, ht0_mono, ht0_cont, fun u => hO_notB _ (hγ0_range ▸ ⟨t_of_u0 u, rfl⟩),
            fun T _ => ht0_inv T (fun x _ => hO_notB _ (hγ0_range ▸ ⟨x, rfl⟩)), hγS0_ic⟩
        · dsimp only [t_fam, γS_fam]; rw [if_neg hs0, dif_pos hs]
          exact Classical.choose_spec (hlift_curve (γ s) (hγ_props s hs').1 (hstay s hs_st 0 ⟨le_rfl, by linarith⟩))
      refine ⟨hspec.2.2.2.2.2, ?_, ?_, ?_⟩
      · dsimp only [γS_fam]; rw [hspec.1, (hγ_props s hs').2.1, hσS_inv s hsS]
      · dsimp only [γS_fam, τ_S]
        rw [hspec.2.2.2.2.1 (τ s) (fun x hx => hstay s hs_st x (by rw [uIcc_of_le hTs.1] at hx; exact ⟨hx.1, le_trans hx.2 hTs.2⟩)),
          (hγ_props s hs').2.2.1, hσS_inv (r s) hrsS]
      · intro u hu hmem
        rcases hmem with ⟨_, ⟨y, hy, rfl⟩, hy_eq⟩
        have ht_gt : 0 < t_fam s u := by rw [← hspec.1]; exact hspec.2.1 hu.1
        have ht_lt : t_fam s u < τ s := by
          have := hspec.2.1 hu.2
          have hinv := hspec.2.2.2.2.1 (τ s) (fun x hx => hstay s hs_st x (by rw [uIcc_of_le hTs.1] at hx; exact ⟨hx.1, le_trans hx.2 hTs.2⟩))
          dsimp only [τ_S] at this; rw [hinv] at this; exact this
        have hπ_hit : γ s (t_fam s u) ∈ T2.invFun j '' (σ '' Ioo (-δ) δ) := by
          rw [← hπ_inv (γ s (t_fam s u)) (hspec.2.2.2.1 u)]
          change π (γS_fam s u) ∈ _
          rw [← hy_eq, hσS_inv y hy, hπ_inv _ (hσS_dom y hy).1]
          exact ⟨σ y, ⟨y, ⟨lt_of_le_of_lt (neg_le_neg hδS_le) hy.1, lt_of_lt_of_le hy.2 hδS_le⟩, rfl⟩, rfl⟩
        exact (hγ_props s hs').2.2.2 (t_fam s u) ⟨ht_gt, ht_lt⟩ hπ_hit
    · dsimp only [γS_fam, t_fam, τ_S]; rw [if_pos rfl]; exact hγS0_per
    · dsimp only [γS_fam, t_fam]; rw [if_pos rfl]; exact hγS0_range
  -- Map `Good` injectively via `O ↦ inv '' O` into `{O_S | IsHyperbolicPeriodicOrbit XS O_S}`!
  let Good : Set (Set T2.carrier) := {O | IsHyperbolicPeriodicOrbit XT O ∧ Disjoint O B}
  have hmaps : MapsTo (fun O => inv '' O) Good {O_S : Set S.carrier | IsHyperbolicPeriodicOrbit XS O_S} :=
    fun O hO => hlift_orbit O hO.1 hO.2
  have hinj : Set.InjOn (fun O => inv '' O) Good := by
    intro O₁ hO₁ O₂ hO₂ heq
    have h1 : π '' (inv '' O₁) = O₁ := by
      ext y; simp only [mem_image, exists_exists_and_eq_and]
      exact ⟨fun ⟨x, hx, hxy⟩ => by rw [hπ_inv x (Set.disjoint_left.mp hO₁.2 hx)] at hxy; exact hxy ▸ hx,
             fun hy => ⟨y, hy, hπ_inv y (Set.disjoint_left.mp hO₁.2 hy)⟩⟩
    have h2 : π '' (inv '' O₂) = O₂ := by
      ext y; simp only [mem_image, exists_exists_and_eq_and]
      exact ⟨fun ⟨x, hx, hxy⟩ => by rw [hπ_inv x (Set.disjoint_left.mp hO₂.2 hx)] at hxy; exact hxy ▸ hx,
             fun hy => ⟨y, hy, hπ_inv y (Set.disjoint_left.mp hO₂.2 hy)⟩⟩
    have heq' : inv '' O₁ = inv '' O₂ := heq
    rw [← h1, heq', h2]
  calc (N : ℕ∞) ≤ Good.encard := hGood_card
    _ = ((fun O => inv '' O) '' Good).encard := (hinj.encard_image).symm
    _ ≤ {O_S : Set S.carrier | IsHyperbolicPeriodicOrbit XS O_S}.encard := Set.encard_le_encard hmaps.image_subset

/-! ## 6. Section 2 Main Dichotomy Theorem -/

/-- **Section 2 (Main Theorem — Uniform finiteness dichotomy on closed surfaces):** -/
theorem theorem_sec2_uniform_finiteness_dichotomy_proof
    (S2 RP2 T2 K : RealAnalyticSurface)
    (SigmaG : ∀ g : ℕ, 2 ≤ g → RealAnalyticSurface)
    (NonorH : ∀ h : ℕ, 3 ≤ h → RealAnalyticSurface)
    (hRP2 : IsStandardRP2 S2 RP2)
    (hK : IsStandardKleinBottle T2 K)
    (hSigma : ∀ g (hg : 2 ≤ g), IsStandardBranchedCover T2 g (SigmaG g hg))
    (hNonor : ∀ h (hh : 3 ≤ h), IsStandardBlowup T2 h (NonorH h hh))
    (hSphere : SphereGlobalFiniteness S2)
    (hClass : ClosedSurfaceClassification S2 RP2 T2 K SigmaG NonorH) :
    ∀ S : RealAnalyticSurface,
      (HasUniformFiniteness S ↔
        Nonempty (RealAnalyticDiffeo S.toRealAnalyticManifold S2.toRealAnalyticManifold) ∨
        Nonempty (RealAnalyticDiffeo S.toRealAnalyticManifold RP2.toRealAnalyticManifold)) ∧
      (¬ (Nonempty (RealAnalyticDiffeo S.toRealAnalyticManifold S2.toRealAnalyticManifold) ∨
          Nonempty (RealAnalyticDiffeo S.toRealAnalyticManifold RP2.toRealAnalyticManifold)) →
        ∃ F : AnalyticVectorFieldFamily T2.toRealAnalyticManifold S,
          ∀ N : ℕ, ∃ p : T2.carrier,
            (N : ℕ∞) ≤ {O : Set S.carrier | IsHyperbolicPeriodicOrbit (F.eval p) O}.encard) := by
  have hS2_uf : HasUniformFiniteness S2 := hSphere hRP2.1
  have hRP2_uf : HasUniformFiniteness RP2 := theorem_sec2_rp2_uniform_finiteness_proof S2 RP2 hRP2 hSphere
  obtain ⟨FT2, hFT2⟩ := torus_unbounded_hyperbolic_family T2 K hK
  have hK_unb : ∃ FK : AnalyticVectorFieldFamily T2.toRealAnalyticManifold K,
      ∀ N : ℕ, ∃ p : T2.carrier,
        (N : ℕ∞) ≤ {O : Set K.carrier | IsHyperbolicPeriodicOrbit (FK.eval p) O}.encard := by
    obtain ⟨FK, hFK⟩ := theorem_sec2_klein_bottle_exact_count_proof T2 K hK
    refine ⟨FK, fun N => ?_⟩
    obtain ⟨p, _, hcard, hhyp, _⟩ := hFK (N + 1) (Nat.succ_pos N)
    refine ⟨p, ?_⟩
    have hsub : {O : Set K.carrier | IsPeriodicOrbit (FK.eval p) O} ⊆
        {O : Set K.carrier | IsHyperbolicPeriodicOrbit (FK.eval p) O} := fun O hO => hhyp O hO
    calc (N : ℕ∞) ≤ ((N + 1 + 1 : ℕ) : ℕ∞) := by exact_mod_cast (by omega : N ≤ N + 1 + 1)
      _ = ((N + 1 : ℕ) + 1 : ℕ∞) := by push_cast; rfl
      _ = {O : Set K.carrier | IsPeriodicOrbit (FK.eval p) O}.encard := hcard.symm
      _ ≤ {O : Set K.carrier | IsHyperbolicPeriodicOrbit (FK.eval p) O}.encard := Set.encard_le_encard hsub
  have hnot_uf_of_unb : ∀ {S : RealAnalyticSurface},
      (∃ F : AnalyticVectorFieldFamily T2.toRealAnalyticManifold S,
        ∀ N : ℕ, ∃ p : T2.carrier,
          (N : ℕ∞) ≤ {O : Set S.carrier | IsHyperbolicPeriodicOrbit (F.eval p) O}.encard) →
      ¬ HasUniformFiniteness S := by
    rintro S ⟨F, hF⟩ huf
    obtain ⟨N, hN⟩ := huf 2 T2.toRealAnalyticManifold T2.compact F
    obtain ⟨p, hp⟩ := hF (N + 1)
    have hsub : {O : Set S.carrier | IsHyperbolicPeriodicOrbit (F.eval p) O} ⊆
        {O : Set S.carrier | IsIsolatedPeriodicOrbit (F.eval p) O} := fun O hO => hO.1
    have hle : ((N + 1 : ℕ) : ℕ∞) ≤ (N : ℕ∞) := le_trans hp (le_trans (Set.encard_le_encard hsub) (hN p))
    have hnat : N + 1 ≤ N := by exact_mod_cast hle
    omega
  intro S
  have hmodel_unb : ¬ (Nonempty (RealAnalyticDiffeo S.toRealAnalyticManifold S2.toRealAnalyticManifold) ∨
      Nonempty (RealAnalyticDiffeo S.toRealAnalyticManifold RP2.toRealAnalyticManifold)) →
      ∃ F : AnalyticVectorFieldFamily T2.toRealAnalyticManifold S,
        ∀ N : ℕ, ∃ p : T2.carrier,
          (N : ℕ∞) ≤ {O : Set S.carrier | IsHyperbolicPeriodicOrbit (F.eval p) O}.encard := by
    intro hnot
    rcases hClass S with h1 | h2 | h3 | h4 | ⟨g, hg, h5⟩ | ⟨h, hh, h6⟩
    · exact absurd (Or.inl h1) hnot
    · exact absurd (Or.inr h2) hnot
    · obtain ⟨e⟩ := h3
      exact unbounded_hyperbolic_of_diffeo e.symm FT2 hFT2
    · obtain ⟨e⟩ := h4
      obtain ⟨FK, hFK⟩ := hK_unb
      exact unbounded_hyperbolic_of_diffeo e.symm FK hFK
    · obtain ⟨e⟩ := h5
      obtain ⟨FS, hFS⟩ := branchedCover_unbounded_hyperbolic T2 g (SigmaG g hg) (hSigma g hg) FT2 hFT2
      exact unbounded_hyperbolic_of_diffeo e.symm FS hFS
    · obtain ⟨e⟩ := h6
      obtain ⟨FS, hFS⟩ := blowup_unbounded_hyperbolic T2 h (NonorH h hh) (hNonor h hh) FT2 hFT2
      exact unbounded_hyperbolic_of_diffeo e.symm FS hFS
  refine ⟨⟨fun huf => ?_, fun hd => ?_⟩, hmodel_unb⟩
  · by_contra hnot
    exact hnot_uf_of_unb (hmodel_unb hnot) huf
  · rcases hd with h1 | h2
    · obtain ⟨e⟩ := h1; exact hasUniformFiniteness_of_diffeo e.symm hS2_uf
    · obtain ⟨e⟩ := h2; exact hasUniformFiniteness_of_diffeo e.symm hRP2_uf

end SurfaceCycles
