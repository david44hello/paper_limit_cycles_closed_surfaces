-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
@[expose] public section
noncomputable section

open Real Set Filter Topology
open scoped ContDiff

namespace Periodic

/-- Joint C² regularity along a compact interval passes to the integral
with fixed limits, as a function of the parameter. -/
theorem smooth_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ → ℝ} {p : E} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, ContDiffAt ℝ 2 (Function.uncurry f) (p, t)) :
    ContDiffAt ℝ 2 (fun x => ∫ t in a..b, f x t) p := by
  -- Compactness gives one parameter neighborhood for the whole interval.
  have hnear : ∀ᶠ x in 𝓝 p, ∀ t ∈ Icc a b, ContDiffAt ℝ 2 (Function.uncurry f) (x, t) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    exact (hf t ht).eventually (by simp)
  obtain ⟨u, hu, hopen, hp⟩ := mem_nhds_iff.mp hnear
  have hprod : ContDiffOn ℝ (2 : ℕ∞) (Function.uncurry f) (u ×ˢ uIcc a b) := by
    rw [uIcc_of_le hab]
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    exact (hu hx t ht).contDiffWithinAt
  exact (hprod.parametric_intervalIntegral (μ := MeasureTheory.volume) hopen).contDiffAt
    (hopen.mem_nhds hp)

/-- Differentiating in the real variable costs one order of joint regularity. -/
private theorem contDiffAt_spatial_deriv {F : Plane → ℝ → ℝ} {p : Plane × ℝ} {n : ℕ∞ω}
    (hF : ContDiffAt ℝ (n + 1) (Function.uncurry F) p) :
    ContDiffAt ℝ n (fun q : Plane × ℝ => deriv (F q.1) q.2) p := by
  have h : ContDiffAt ℝ (n + 1)
      (Function.uncurry fun (q : Plane × ℝ) (y : ℝ) => F q.1 y) (p, p.2) :=
    hF.comp (f := fun u : (Plane × ℝ) × ℝ => (u.1.1, u.2)) (p, p.2) (by fun_prop)
  exact (h.fderiv_succ (g := Prod.snd) contDiffAt_snd).clm_apply
    (contDiffAt_const (c := (1 : ℝ)))

private theorem eventually_close_to_zero_slice {F : Plane → ℝ → ℝ} {x η : ℝ}
    (hF : ContinuousAt (Function.uncurry F) (0, x)) (hη : 0 < η) :
    ∀ᶠ q : Plane × ℝ in 𝓝 (0, x), |F q.1 q.2 - F 0 q.2| < η := by
  have hzero : ContinuousAt (fun q : Plane × ℝ => F 0 q.2) (0, x) :=
    hF.comp (f := fun q : Plane × ℝ => ((0 : Plane), q.2)) (x := (0, x)) (by fun_prop)
  have h : ContinuousAt (fun q : Plane × ℝ => |F q.1 q.2 - F 0 q.2|) (0, x) :=
    (hF.sub hzero).abs
  exact h.tendsto (gt_mem_nhds (by simpa using hη))

/-- As both parameters tend to zero, the values and the first two spatial
derivatives converge uniformly on a compact set to those of the zero slice. -/
theorem uniform_C2_of_contDiffAt_plane {F : Plane → ℝ → ℝ} {K : Set ℝ} (hK : IsCompact K)
    (hF : ∀ x ∈ K, ContDiffAt ℝ 2 (Function.uncurry F) (0, x)) :
    ∀ η > 0, ∀ᶠ p in 𝓝 (0 : Plane), ∀ x ∈ K,
      |F p x - F 0 x| < η ∧
      |deriv (F p) x - deriv (F 0) x| < η ∧
      |deriv (deriv (F p)) x - deriv (deriv (F 0)) x| < η := by
  intro η hη
  apply hK.eventually_forall_of_forall_eventually
  intro x hx
  have h₀ := hF x hx
  have h₁ := contDiffAt_spatial_deriv (n := 1) h₀
  have h₂ := contDiffAt_spatial_deriv (F := fun p => deriv (F p)) (n := 0) h₁
  exact (eventually_close_to_zero_slice h₀.continuousAt hη).and
    ((eventually_close_to_zero_slice (F := fun p => deriv (F p)) h₁.continuousAt hη).and
      (eventually_close_to_zero_slice (F := fun p => deriv (deriv (F p))) h₂.continuousAt hη))

end Periodic
