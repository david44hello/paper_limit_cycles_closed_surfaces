-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
public import Periodic.Stability
public import Periodic.Compose
@[expose] public section
noncomputable section
open Set Filter Topology

namespace Periodic.Stability

/-- The parameter tends to infinity while the input tends to a positive point. -/
private def JointLimit (F : Scalar) (f : ℝ → ℝ) : Prop :=
  ∀ x, 0 < x → Tendsto (fun p : Plane => F p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (f x))

variable {F : Scalar} {f : ℝ → ℝ}

private theorem JointLimit.pointwise (h : JointLimit F f) (x : ℝ) (hx : 0 < x) :
    Tendsto (fun N => F N x) atTop (𝓝 (f x)) :=
  (h x hx).comp (tendsto_id.prodMk tendsto_const_nhds)

/-- Every closed neighborhood of the limit at x contains the approximating values
for nearby inputs and large parameters, hence also their pointwise limits. -/
private theorem JointLimit.continuousAt (h : JointLimit F f) (x : ℝ) (hx : 0 < x) :
    ContinuousAt f x := by
  refine (closed_nhds_basis (f x)).tendsto_right_iff.mpr ?_
  rintro s ⟨hs, hclosed⟩
  have hnear : ∀ᶠ y in 𝓝 x, ∀ᶠ N in atTop, F N y ∈ s :=
    (tendsto_prod_swap.eventually ((h x hx).eventually (eventually_mem_set.mpr hs))).curry
  filter_upwards [Ioi_mem_nhds hx, hnear] with y hy hys
  exact hclosed.mem_of_tendsto (h.pointwise y hy) hys

private theorem JointLimit.uniformNear (h : JointLimit F f) (x : ℝ) (hx : 0 < x) :
    TendstoUniformlyOnFilter F f atTop (𝓝 x) := by
  have hf := (h.continuousAt x hx).tendsto.comp (tendsto_snd (f := (atTop : Filter ℝ)))
  exact (hf.prodMk_nhds (h x hx)).mono_right (nhds_le_uniformity _)

/-- Compactness gives one parameter threshold for the entire closed interval. -/
private theorem eventually_on_interval {P : Plane → Prop}
    (h : ∀ x : ℝ, 0 < x → ∀ᶠ p in atTop ×ˢ 𝓝 x, P p) {a b : ℝ} (ha : 0 < a) :
    ∀ᶠ N in atTop, ∀ y ∈ Icc a b, P (N, y) := by
  have hnear : ∀ᶠ p in atTop ×ˢ 𝓝ˢ (Icc a b), P p :=
    isCompact_Icc.mem_prod_nhdsSet_of_forall fun x hx => h x (ha.trans_le hx.1)
  exact hnear.curry.mono fun _ hN => hN.self_of_nhdsSet

private theorem JointLimit.uniformOn (h : JointLimit F f) {a b : ℝ} (ha : 0 < a) :
    TendstoUniformlyOn F f atTop (Icc a b) := by
  intro u hu
  exact eventually_on_interval (P := fun p => (f p.2, F p.1 p.2) ∈ u)
    (fun x hx => h.uniformNear x hx u hu) ha

/-- Joint limits of values and input derivatives give compact C¹ convergence
on the positive half-line. Differentiability of the approximants is needed
only locally for sufficiently large parameters. -/
theorem compact_derivative {f : ℝ → ℝ} {F : Scalar} (hf : ∀ x, 0 < x → 0 < f x)
    (hloc : ∀ x, 0 < x → ∃ d : ℝ,
      Tendsto (fun p : Plane => F p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (f x)) ∧
      Tendsto (fun p : Plane => deriv (F p.1) p.2) (atTop ×ˢ 𝓝 x) (𝓝 d) ∧
      (∀ᶠ p : Plane in atTop ×ˢ 𝓝 x, DifferentiableAt ℝ (F p.1) p.2)) :
    Compose.Approx f F := by
  choose! d hd using hloc
  have hval : JointLimit F f := fun x hx => (hd x hx).1
  have hder : JointLimit (fun N => deriv (F N)) d := fun x hx => (hd x hx).2.1
  have hdiff : ∀ x, 0 < x → HasDerivAt f (d x) x := by
    intro x hx
    refine hasDerivAt_of_tendstoUniformlyOnFilter (f := F) (hder.uniformNear x hx) ?_ ?_
    · exact (hd x hx).2.2.mono fun _ hp => hp.hasDerivAt
    · exact eventually_of_mem (Ioi_mem_nhds hx) hval.pointwise
  have hderiv : JointLimit (fun N => deriv (F N)) (deriv f) := by
    intro x hx
    rw [(hdiff x hx).deriv]
    exact hder x hx
  refine ⟨hf, fun x hx => (hdiff x hx).differentiableAt.differentiableWithinAt,
    fun x hx => (hderiv.continuousAt x hx).continuousWithinAt, ?_,
    fun _ _ ha _ => hval.uniformOn ha, fun _ _ ha _ => hderiv.uniformOn ha⟩
  intro a b ha _
  have h := eventually_on_interval (P := fun p => DifferentiableAt ℝ (F p.1) p.2)
    (b := b) (fun x hx => (hd x hx).2.2) ha
  exact h.mono fun _ hN x hx => (hN x hx).differentiableWithinAt

end Periodic.Stability
