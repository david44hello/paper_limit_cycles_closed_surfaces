-- Adapted from https://github.com/google-deepmind/formal-papers/tree/da9b15ab8c9721efc19d9b9763e6ece65ddc7db7/PaperLib/Analysis/ODE/AnalyticSystem.lean
-- Modified excerpt under the Apache License 2.0. See NOTICE and lean/licenses/.
-- Modified excerpt of google-deepmind/formal-papers, revision da9b15ab8c97.
-- Only the dependencies of the analytic flow theorem are retained. See LICENSE.
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Periodic.AnalyticSupport.TauCeti.Analysis.Analytic.ConvergenceRadius

/-!
# Real-Analytic Autonomous Systems and Closed-Interval Analytic Extensions

Local real-analytic Cauchy existence and uniqueness for autonomous first-order ordinary differential
equations `Z'(t) = P(Z(t))` on an arbitrary real Banach space `E`, together with interior
analyticity and open-neighborhood analytic extension across compact intervals `[a, b]`.

The existence theorem uses Cauchy's method of majorants directly on the `FormalMultilinearSeries`
expansion of `P`: after recentering to `(t₀, z₀) = (0, 0)` and obtaining a geometric coefficient
bound `‖p k‖ * r ^ k ≤ M`, we construct the formal Taylor coefficients `a n : E` recursively over
`Composition n` and compare `‖a n‖` termwise against the scalar majorant `b n : ℝ` solving
`w'(t) = M / (1 - w(t) / r)` with `w(0) = 0`, whose explicit real-analytic solution
`w(t) = r * (1 - (1 - 2 * M * t / r) ^ (1 / 2))` certifies a positive radius of convergence.

## Main declarations

- `ODE.exists_analyticAt_autonomous_ode_cauchy`: local real-analytic solution on an open interval
  `(t₀ - δ, t₀ + δ)` for any vector field `P : E → E` real-analytic at `z₀` on a real Banach space
  `E`.
- `ODE.eventuallyEq_of_hasDerivAt_autonomous_ode`: local germ uniqueness for any two solutions of an
  autonomous ODE `Z'(t) = P(Z(t))` agreeing at `t₀` where `P` is real-analytic at `Z t₀`.
- `ODE.exists_unique_analyticAt_autonomous_ode_cauchy`: germ existence and uniqueness of a
  real-analytic solution to `Z'(t) = P(Z(t))`, `Z(t₀) = z₀`.
- `ODE.eqOn_Icc_of_hasDerivWithinAt_autonomous_ode`: uniqueness on a compact interval `[a, b]` for
  solutions of `Z'(t) = P(Z(t))` with `P` real-analytic along the trajectory.
- `ODE.analyticOnNhd_Ioo_of_hasDerivWithinAt_Icc`: interior real-analyticity on `(a, b)` of any
  `[a, b]`-solution to an autonomous ODE whose vector field is real-analytic along the trajectory.
- `ODE.exists_analyticOnNhd_Ioo_sub_add_of_hasDerivWithinAt_Icc`: closed-interval analytic extension
  producing `ε > 0` and an analytic solution `Z_ext` on `(a - ε, b + ε)` agreeing with `Z` on
  `[a, b]`.
- `ODE.exists_analytic_extension_exp_witness`, `ODE.not_unique_autonomous_ode_two_sqrt_abs`:
  nontrivial active witness (`Z' = Z`, `Z = exp` on `[0, 1]`) and sharpness counterexample
  (`P z = 2 * √|z|`, Peano non-uniqueness when analyticity fails).

## References

* Andronikos Paliathanasis, *New cosmological solutions in hybrid metric-Palatini gravity from
  dynamical symmetries*, arXiv:2011.05615 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace ODE

/-! ### 1. Banach-Space Cauchy Majorant Machinery -/

/-! ### 2. Local Real-Analytic Autonomous Cauchy Existence and Uniqueness -/

section LocalCauchy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Local forward-and-backward Grönwall uniqueness on a small ball around `t₀` whenever `P` is
strictly differentiable (in particular real-analytic) at `Z₁ t₀`. -/
private lemma eventuallyEq_of_hasDerivWithinAt_autonomous_ode_aux {P : E → E} {Z₁ Z₂ : ℝ → E}
    {t₀ a b : ℝ} (ht₀ : t₀ ∈ Icc a b) (hZ₁_eq : Z₁ t₀ = Z₂ t₀)
    (hP : AnalyticAt ℝ P (Z₁ t₀))
    (hZ₁_cont : ContinuousOn Z₁ (Icc a b))
    (hZ₂_cont : ContinuousOn Z₂ (Icc a b))
    (hZ₁_ode : ∀ t ∈ Icc a b, HasDerivWithinAt Z₁ (P (Z₁ t)) (Icc a b) t)
    (hZ₂_ode : ∀ t ∈ Icc a b, HasDerivWithinAt Z₂ (P (Z₂ t)) (Icc a b) t) :
    Z₁ =ᶠ[𝓝[Icc a b] t₀] Z₂ := by
  obtain ⟨K, U, hU_mem, hlip⟩ := hP.hasStrictFDerivAt.exists_lipschitzOnWith
  have hZ₁_nhds : ContinuousWithinAt Z₁ (Icc a b) t₀ := hZ₁_cont t₀ ht₀
  have hZ₂_nhds : ContinuousWithinAt Z₂ (Icc a b) t₀ := hZ₂_cont t₀ ht₀
  have hmem₁ : ∀ᶠ t in 𝓝[Icc a b] t₀, Z₁ t ∈ U := hZ₁_nhds.eventually hU_mem
  have hmem₂ : ∀ᶠ t in 𝓝[Icc a b] t₀, Z₂ t ∈ U :=
    hZ₂_nhds.eventually (hZ₁_eq ▸ hU_mem)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hmem₁.and hmem₂)
  have hsub_nhds : Metric.ball t₀ ε ∩ Icc a b ∈ 𝓝[Icc a b] t₀ := by
    rw [Set.inter_comm]
    exact inter_mem_nhdsWithin _ (Metric.ball_mem_nhds t₀ hε)
  refine Filter.mem_of_superset hsub_nhds fun t ht ↦ ?_
  have ht_dist : dist t t₀ < ε := Metric.mem_ball.mp ht.1
  have ht_Icc : t ∈ Icc a b := ht.2
  rcases le_total t₀ t with hle | hle
  · -- Forward uniqueness on `[t₀, t]`
    have hsub : Icc t₀ t ⊆ Icc a b := Icc_subset_Icc ht₀.1 ht_Icc.2
    have ht_lt : t - t₀ < ε := by
      rwa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)] at ht_dist
    have hmemU : ∀ s ∈ Ico t₀ t, Z₁ s ∈ U ∧ Z₂ s ∈ U := fun s hs ↦
      hball ⟨by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
        linarith [hs.2], hsub (Ico_subset_Icc_self hs)⟩
    have hdist_le := dist_le_of_trajectories_ODE_of_mem
      (v := fun _ ↦ P) (s := fun _ ↦ U) (K := K) (a := t₀) (b := t) (δ := 0)
      (fun _ _ ↦ hlip) (hZ₁_cont.mono hsub)
      (fun s hs ↦ (hZ₁_ode s (hsub (Ico_subset_Icc_self hs))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨ht₀.1.trans hs.1, hs.2.trans_le ht_Icc.2⟩))
      (fun s hs ↦ (hmemU s hs).1) (hZ₂_cont.mono hsub)
      (fun s hs ↦ (hZ₂_ode s (hsub (Ico_subset_Icc_self hs))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨ht₀.1.trans hs.1, hs.2.trans_le ht_Icc.2⟩))
      (fun s hs ↦ (hmemU s hs).2) (by rw [hZ₁_eq, dist_self])
    have h0 := hdist_le t ⟨hle, le_rfl⟩
    simp only [zero_mul] at h0
    exact dist_le_zero.mp h0
  · -- Backward uniqueness on `[t, t₀]` via time reversal `s ↦ Z (-s)` on `[-t₀, -t]`
    have hsub : Icc t t₀ ⊆ Icc a b := Icc_subset_Icc ht_Icc.1 ht₀.2
    have hneg_lip : LipschitzOnWith K (fun x ↦ -P x) U := fun x hx y hy ↦ by
      simpa [edist_neg_neg] using hlip hx hy
    have hrev_cont : ∀ {Z : ℝ → E}, ContinuousOn Z (Icc a b) →
        ContinuousOn (fun s ↦ Z (-s)) (Icc (-t₀) (-t)) := fun hZ ↦
      hZ.comp continuousOn_neg fun s hs ↦ hsub ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hrev_ode : ∀ {Z : ℝ → E},
        (∀ s ∈ Icc a b, HasDerivWithinAt Z (P (Z s)) (Icc a b) s) →
        ∀ s ∈ Ico (-t₀) (-t), HasDerivWithinAt (fun u ↦ Z (-u)) (-P (Z (-s))) (Ici s) s := by
      intro Z hZ s hs
      have hmaps : MapsTo (fun u : ℝ ↦ -u) (Icc s (-t)) (Icc a b) := fun u hu ↦
        hsub ⟨by linarith [hu.2], by linarith [hu.1, hs.1]⟩
      have hZ_within := hZ (-s) (hsub ⟨by linarith [hs.2], by linarith [hs.1]⟩)
      have hcomp' : HasDerivWithinAt (fun u ↦ Z (-u)) (-P (Z (-s))) (Icc s (-t)) s := by
        simpa [Function.comp_def] using
          (hZ_within.scomp s ((hasDerivAt_neg s).hasDerivWithinAt) hmaps)
      exact hcomp'.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hs.2)
    have ht_lt : t₀ - t < ε := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle)] at ht_dist; linarith
    have hmemU : ∀ s ∈ Ico (-t₀) (-t), Z₁ (-s) ∈ U ∧ Z₂ (-s) ∈ U := fun s hs ↦
      hball ⟨by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith [hs.1])]
        linarith [hs.2], hsub ⟨by linarith [hs.2], by linarith [hs.1]⟩⟩
    have hdist_le := dist_le_of_trajectories_ODE_of_mem
      (v := fun _ x ↦ -P x) (s := fun _ ↦ U) (K := K) (a := -t₀) (b := -t) (δ := 0)
      (fun _ _ ↦ hneg_lip) (hrev_cont hZ₁_cont) (hrev_ode hZ₁_ode) (fun s hs ↦ (hmemU s hs).1)
      (hrev_cont hZ₂_cont) (hrev_ode hZ₂_ode) (fun s hs ↦ (hmemU s hs).2) (by simp [hZ₁_eq])
    have h0 := hdist_le (-t) ⟨neg_le_neg hle, le_rfl⟩
    simp only [neg_neg, zero_mul] at h0
    exact dist_le_zero.mp h0

end LocalCauchy

/-! ### 3. Compact-Interval Uniqueness, Interior Analyticity, and Analytic Extension -/

section ClosedIntervalExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Compact-interval uniqueness for autonomous ODEs**: if two continuous curves `Z₁, Z₂` on
`[a, b]` solve `Z'(t) = P (Z t)` within `[a, b]`, agree at some `t₀ ∈ [a, b]`, and `P` is
real-analytic at every point `Z₁ t` (`t ∈ [a, b]`), then `Z₁ = Z₂` on all of `[a, b]`. -/
theorem eqOn_Icc_of_hasDerivWithinAt_autonomous_ode {P : E → E} {Z₁ Z₂ : ℝ → E} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (hZ₁_eq : Z₁ t₀ = Z₂ t₀)
    (hZ₁_cont : ContinuousOn Z₁ (Icc a b)) (hZ₂_cont : ContinuousOn Z₂ (Icc a b))
    (hZ₁_ode : ∀ t ∈ Icc a b, HasDerivWithinAt Z₁ (P (Z₁ t)) (Icc a b) t)
    (hZ₂_ode : ∀ t ∈ Icc a b, HasDerivWithinAt Z₂ (P (Z₂ t)) (Icc a b) t)
    (hP : ∀ t ∈ Icc a b, AnalyticAt ℝ P (Z₁ t)) :
    EqOn Z₁ Z₂ (Icc a b) := by
  let S : Set (Icc a b) := {x : Icc a b | Z₁ x = Z₂ x}
  have hS_closed : IsClosed S :=
    isClosed_eq hZ₁_cont.domRestrict hZ₂_cont.domRestrict
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hev : Z₁ =ᶠ[𝓝[Icc a b] (x : ℝ)] Z₂ :=
      eventuallyEq_of_hasDerivWithinAt_autonomous_ode_aux x.property hx (hP x x.property)
        hZ₁_cont hZ₂_cont hZ₁_ode hZ₂_ode
    rw [eventuallyEq_iff_exists_mem] at hev
    obtain ⟨U, hU_mem, hU_eq⟩ := hev
    rw [mem_nhdsWithin] at hU_mem
    obtain ⟨V, hV_open, hxV, hVU⟩ := hU_mem
    refine Filter.mem_of_superset (hV_open.preimage continuous_subtypeVal |>.mem_nhds hxV) ?_
    intro y hy
    exact hU_eq (hVU ⟨hy, y.property⟩)
  have : PreconnectedSpace (Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
  have hclopen : IsClopen S := ⟨hS_closed, hS_open⟩
  have hne : S.Nonempty := ⟨⟨t₀, ht₀⟩, hZ₁_eq⟩
  have huniv : S = univ := hclopen.eq_univ hne
  intro t ht
  have : (⟨t, ht⟩ : Icc a b) ∈ S := by rw [huniv]; trivial
  exact this

end ClosedIntervalExtension

/-! ### 4. Nontrivial Active Witness and Non-Analytic Sharpness Counterexample -/

end ODE
