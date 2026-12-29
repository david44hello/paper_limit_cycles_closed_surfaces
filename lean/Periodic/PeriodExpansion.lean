-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
public import Periodic.Center
public import Periodic.Tilt
@[expose] public section
noncomputable section

open Real Set Filter Topology
open scoped ContDiff

namespace Periodic.PeriodExpansion

/-- Differentiating a slice in its spatial variable preserves joint regularity
up to the loss of one derivative. -/
theorem contDiffAt_deriv_snd {F : Scalar} {p : Plane} {n : ℕ∞ω}
    (hF : ContDiffAt ℝ (n + 1) (Function.uncurry F) p) :
    ContDiffAt ℝ n (fun q : Plane => deriv (F q.1) q.2) p := by
  have h : ContDiffAt ℝ (n + 1)
      (Function.uncurry fun (q : Plane) (y : ℝ) => F q.1 y) (p, p.2) :=
    hF.comp (f := fun u : Plane × ℝ => (u.1.1, u.2)) (p, p.2) (by fun_prop)
  exact (h.fderiv_succ (g := Prod.snd) contDiffAt_snd).clm_apply
    (contDiffAt_const (c := (1 : ℝ)))

private theorem eventually_close_to_zero_slice {F : Scalar} {x η : ℝ}
    (hF : ContinuousAt (Function.uncurry F) (0, x)) (hη : 0 < η) :
    ∀ᶠ p : Plane in 𝓝 (0, x), |F p.1 p.2 - F 0 p.2| < η := by
  have hzero : ContinuousAt (fun p : Plane => F 0 p.2) (0, x) :=
    hF.comp (f := fun p : Plane => ((0 : ℝ), p.2)) (x := (0, x)) (by fun_prop)
  have h : ContinuousAt (fun p : Plane => |F p.1 p.2 - F 0 p.2|) (0, x) :=
    (hF.sub hzero).abs
  exact h.tendsto (gt_mem_nhds (by simpa using hη))

/-- Joint C² regularity along the zero slice gives uniform convergence to that
slice on a compact set, simultaneously for the values and both spatial derivatives. -/
theorem uniform_C2_of_contDiffAt {F : Scalar} {K : Set ℝ} (hK : IsCompact K)
    (hF : ∀ x ∈ K, ContDiffAt ℝ 2 (Function.uncurry F) (0, x)) :
    ∀ η > 0, ∀ᶠ κ in 𝓝 (0 : ℝ), ∀ x ∈ K,
      |F κ x - F 0 x| < η ∧
      |deriv (F κ) x - deriv (F 0) x| < η ∧
      |deriv (deriv (F κ)) x - deriv (deriv (F 0)) x| < η := by
  intro η hη
  apply hK.eventually_forall_of_forall_eventually
  intro x hx
  have h₀ := hF x hx
  have h₁ := contDiffAt_deriv_snd (n := 1) h₀
  have h₂ := contDiffAt_deriv_snd (F := fun κ => deriv (F κ)) (n := 0) h₁
  exact (eventually_close_to_zero_slice h₀.continuousAt hη).and
    ((eventually_close_to_zero_slice (F := fun κ => deriv (F κ)) h₁.continuousAt hη).and
      (eventually_close_to_zero_slice (F := fun κ => deriv (deriv (F κ))) h₂.continuousAt hη))

/-- The normalized sum of the two reciprocal time factors. -/
def g (E : ℝ → ℝ) (τ κ x : ℝ) : ℝ :=
  (1 / Center.S (κ * (-1 + τ) * x) + 1 / Center.S (κ * (1 + τ) * E x) - 2) / κ

/-- The difference quotient of a single reciprocal factor, extended to zero. -/
private def reciprocalSlope (κ z : ℝ) : ℝ :=
  -z * (1 + κ * z) / Center.S (κ * z)

private theorem reciprocalSlope_eq {κ : ℝ} (hκ : κ ≠ 0) (z : ℝ) :
    reciprocalSlope κ z = (1 / Center.S (κ * z) - 1) / κ := by
  unfold reciprocalSlope
  have hS := (Center.S_pos (κ * z)).ne'
  rw [div_eq_div_iff hS hκ, sub_mul, div_mul_cancel₀ _ hS]
  unfold Center.S
  ring

private theorem contDiffAt_reciprocalSlope {z : Plane → ℝ} {p : Plane}
    (hz : ContDiffAt ℝ 2 z p) :
    ContDiffAt ℝ 2 (fun q => reciprocalSlope q.1 (z q)) p := by
  unfold reciprocalSlope
  apply ContDiffAt.fun_div
  · fun_prop
  · unfold Center.S
    fun_prop
  · exact (Center.S_pos _).ne'

/-- The two contributions extend jointly through zero parameter. -/
private def extension (E : ℝ → ℝ) (τ κ x : ℝ) : ℝ :=
  reciprocalSlope κ ((-1 + τ) * x) + reciprocalSlope κ ((1 + τ) * E x)

private theorem extension_eq_g (E : ℝ → ℝ) (τ : ℝ) {κ : ℝ} (hκ : κ ≠ 0) :
    extension E τ κ = g E τ κ := by
  funext x
  unfold extension g
  rw [reciprocalSlope_eq hκ, reciprocalSlope_eq hκ, ← mul_assoc, ← mul_assoc κ (1 + τ)]
  ring

private theorem extension_zero (E : ℝ → ℝ) (τ : ℝ) :
    extension E τ 0 = Tilt.L E τ := by
  funext x
  simp [extension, reciprocalSlope, Center.S, Tilt.L]
  ring

private theorem contDiffAt_extension {E : ℝ → ℝ} {x : ℝ} (hE : ContDiffAt ℝ 2 E x) (τ : ℝ) :
    ContDiffAt ℝ 2 (Function.uncurry (extension E τ)) (0, x) := by
  have h : ContDiffAt ℝ 2 (fun p : Plane => E p.2) (0, x) :=
    hE.comp (0, x) contDiffAt_snd
  exact (contDiffAt_reciprocalSlope (z := fun p => (-1 + τ) * p.2) (by fun_prop)).add
    (contDiffAt_reciprocalSlope (z := fun p => (1 + τ) * E p.2) (by fun_prop))

/-- As the positive parameter tends to zero, the normalized period expression
converges uniformly in C² to the affine tilt. Ordinary derivatives are used at
both endpoints, so regularity is assumed there in ambient neighborhoods. -/
theorem g_tendsto_C2 {E : ℝ → ℝ} {l r : ℝ}
    (hE : ∀ x ∈ Icc l r, ContDiffAt ℝ 2 E x) (τ : ℝ) :
    ∀ η > 0, ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ x ∈ Icc l r,
      |g E τ κ x - Tilt.L E τ x| < η ∧
      |deriv (g E τ κ) x - deriv (Tilt.L E τ) x| < η ∧
      |deriv (deriv (g E τ κ)) x - deriv (deriv (Tilt.L E τ)) x| < η := by
  intro η hη
  have h := uniform_C2_of_contDiffAt (F := extension E τ) isCompact_Icc
    (fun x hx => contDiffAt_extension (hE x hx) τ) η hη
  filter_upwards [self_mem_nhdsWithin, h.filter_mono nhdsWithin_le_nhds] with κ hκ hclose
  rw [extension_eq_g E τ (ne_of_gt hκ), extension_zero] at hclose
  exact hclose

end Periodic.PeriodExpansion
