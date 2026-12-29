-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
public import Periodic.AnalyticODE
public import Periodic.PiecewiseShift
public import Periodic.Stability
public import Periodic.Endpoint
@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Periodic

namespace LiftAnalytic
open Stability

/-- The spatial derivative agrees locally with the joint differential
evaluated in the state direction. -/
private theorem smooth_of_analytic {f : Scalar} {t y : ℝ}
    (h : AnalyticAt ℝ (Function.uncurry f) (t, y)) : Smooth f t y := by
  have hs : AnalyticAt ℝ (fun x : ℝ => (t, x)) y :=
    analyticAt_const.prod analyticAt_id
  refine ⟨h.continuousAt, ?_, (h.comp hs).contDiffAt⟩
  have hd : ContinuousAt (fun z => fderiv ℝ (Function.uncurry f) z (0, 1)) (t, y) :=
    h.fderiv.continuousAt.clm_apply continuousAt_const
  apply hd.congr_of_eventuallyEq
  filter_upwards [h.eventually_analyticAt] with z hz
  have hv : HasDerivAt (fun x => (z.1, x)) (0, 1) z.2 :=
    (hasDerivAt_const _ z.1).prodMk (hasDerivAt_id' _)
  exact (hz.differentiableAt.hasFDerivAt.comp_hasDerivAt z.2 hv).deriv

variable {G : Family} {T : ℝ} {U : Motion} {x : ℝ}

/-- Compactness in time makes the bound and the domain of analyticity
uniform in both the parameter and the initial value. -/
private theorem nearby_graph
    (hp : ∀ t ∈ Icc 0 T, AnalyticAt ℝ (Function.uncurry U) ((0, x), t))
    (hf : ∀ t ∈ Icc 0 T, AnalyticAt ℝ (Family.atPoint G) (0, t, U (0, x) t)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z : Plane in 𝓝 (0, x), ∀ t ∈ Icc 0 T,
      |U z t| ≤ C ∧ AnalyticAt ℝ (Function.uncurry (G z.1)) (t, U z t) := by
  have hc : ContinuousOn (U (0, x)) (Icc 0 T) := fun t ht =>
    ((hp t ht).continuousAt.comp (f := fun s : ℝ => ((0, x), s))
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨C, hC⟩ := exists_gt (max M 0)
  refine ⟨C, (le_max_right _ _).trans_lt hC, ?_⟩
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro t ht
  have hlt : |U (0, x) t| < C := by
    simpa only [Real.norm_eq_abs] using ((hM t ht).trans (le_max_left _ _)).trans_lt hC
  have hpath := (hp t ht).continuousAt
  have hgraph : ContinuousAt (fun q : Plane × ℝ => (q.1.1, q.2, U q.1 q.2)) ((0, x), t) :=
    continuousAt_fst.fst.prodMk (continuousAt_snd.prodMk hpath)
  filter_upwards [hpath.abs.eventually (gt_mem_nhds hlt),
    hgraph.eventually (hf t ht).eventually_analyticAt] with q hbound hfield
  have hslice : AnalyticAt ℝ (fun p : Plane => (q.1.1, p)) (q.2, U q.1 q.2) :=
    analyticAt_const.prod analyticAt_id
  exact ⟨le_of_lt hbound, hfield.comp hslice⟩

/-- At each nearby datum the endpoint agrees as a germ in the initial
value with the terminal map, so the first variation differentiates it. -/
private theorem nearby_valid (variation : FirstVariation) (hT : 0 < T)
    (hr : ∀ᶠ z : Plane in 𝓝 (0, x), U z 0 = z.2 ∧ Ready (G z.1) 0 T (U z)) :
    ∀ᶠ z : Plane in 𝓝 (0, x), ValidMotion G T U z := by
  filter_upwards [hr.eventually_nhds] with z hz
  obtain ⟨h0, hu⟩ := hz.self_of_nhds
  have he : (fun y => U (z.1, y) T) =ᶠ[𝓝 z.2] terminalMap (G z.1) 0 T := by
    have hs : ContinuousAt (fun y : ℝ => (z.1, y)) z.2 :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [hs.eventually hz] with y hy
    have eq := ready_unique hT hy.2
    rw [hy.1] at eq
    exact eq.symm
  have hd := variation (G z.1) 0 T hT (U z) hu
  rw [h0] at hd
  exact ⟨h0, hu.1, (hd.congr_of_eventuallyEq he).sub (hasDerivAt_id' _)⟩

/-- For additive forcing the initial value stays fixed. Subtracting it
from the terminal value leaves the parameter derivative unchanged. -/
private theorem forcing_displacement (forcing : ForcingFormula) (hT : 0 < T)
    {u : ℝ → ℝ} (he : EqOn (U (0, x)) u (Icc 0 T))
    (hg : ∀ t ∈ Icc 0 T, AnalyticAt ℝ (Family.atPoint G) (0, t, u t))
    (hp : ∀ t ∈ Icc 0 T, AnalyticAt ℝ (Function.uncurry U) ((0, x), t))
    (hs : ∀ᶠ z : Plane in 𝓝 (0, x), U z 0 = z.2 ∧ Solves (G z.1) 0 T (U z))
    (hadd : ∀ p t y, G p t y = G 0 t y + p) :
    deriv (fun p => displacement U T p x) 0 =
      ∫ t in (0:ℝ)..T, exp (∫ s in t..T, deriv (G 0 s) (u s)) := by
  let w : Scalar := fun p => U (p, x)
  have hf : ∀ t ∈ Icc 0 T, AnalyticAt ℝ (Function.uncurry (G 0)) (t, w 0 t) := by
    intro t ht
    change AnalyticAt ℝ (Function.uncurry (G 0)) (t, U (0, x) t)
    rw [he ht]
    have hi : AnalyticAt ℝ (fun z : Plane => ((0 : ℝ), z)) (t, u t) :=
      analyticAt_const.prod analyticAt_id
    exact (hg t ht).comp hi
  have hw : ∀ t ∈ Icc 0 T, AnalyticAt ℝ (Function.uncurry w) (0, t) := by
    intro t ht
    have hi : AnalyticAt ℝ (fun z : Plane => ((z.1, x), z.2)) (0, t) :=
      (analyticAt_fst.prod analyticAt_const).prod analyticAt_snd
    exact (hp t ht).comp_of_eq hi rfl
  have hsol : ∀ᶠ p : ℝ in 𝓝 0, w p 0 = x ∧ Solves (fun t y => G 0 t y + p) 0 T (w p) := by
    have hi : ContinuousAt (fun p : ℝ => (p, x)) 0 := continuousAt_id.prodMk continuousAt_const
    filter_upwards [hi.eventually hs] with p h
    refine ⟨h.1, ?_⟩
    rw [← show G p = (fun t y => G 0 t y + p) from funext fun t => funext (hadd p t)]
    exact h.2
  change deriv (fun p => w p T - x) 0 = _
  rw [deriv_sub_const, forcing (G 0) 0 T x w hT hf hw hsol]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hT.le]
  intro t ht
  apply congrArg Real.exp
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht.2]
  intro s hs'
  exact congrArg (deriv (G 0 s)) (he ⟨ht.1.trans hs'.1, hs'.2⟩)

end LiftAnalytic

open LiftAnalytic

/-- Restrict analytic dependence to the first parameter and recover
the initial-value and additive-forcing variations of the displacement. -/
theorem liftAnalytic (ode : AnalyticODE) (forcing : ForcingFormula)
    (variation : Stability.FirstVariation) : AnalyticIVP := by
  intro G T hT
  let f : TwoParameters := fun p => G p.1
  obtain ⟨V, hV⟩ := ode f 0 T hT
  let U : Motion := fun z => V (z.1, 0) z.2
  refine ⟨U, ?_⟩
  intro u hu hg
  have hf : ∀ t ∈ Icc 0 T, AnalyticAt ℝ (jointField f) (0, t, u t) := by
    intro t ht
    have hi : AnalyticAt ℝ (fun z : Plane × Plane => (z.1.1, z.2)) (0, t, u t) :=
      (analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd
    exact (hg t ht).comp_of_eq hi rfl
  obtain ⟨he, ha, hv⟩ := hV u hu hf
  have heq : EqOn (U (0, u 0)) u (Icc 0 T) := he
  have hp : ∀ t ∈ Icc 0 T, AnalyticAt ℝ (Function.uncurry U) ((0, u 0), t) := by
    intro t ht
    have hi : AnalyticAt ℝ (fun z : Plane × ℝ => (((z.1.1, (0 : ℝ)), z.1.2), z.2))
        ((0, u 0), t) :=
      (((analyticAt_fst.comp analyticAt_fst).prod analyticAt_const).prod
        (analyticAt_snd.comp analyticAt_fst)).prod analyticAt_snd
    exact (ha t ht).comp_of_eq hi rfl
  have hs : ∀ᶠ z : Plane in 𝓝 (0, u 0), U z 0 = z.2 ∧ Solves (G z.1) 0 T (U z) := by
    have hi : ContinuousAt (fun z : Plane => ((z.1, (0 : ℝ)), z.2)) (0, u 0) :=
      (continuousAt_fst.prodMk continuousAt_const).prodMk continuousAt_snd
    exact hi.eventually hv
  obtain ⟨C, hC, hnear⟩ := nearby_graph (G := G) hp (fun t ht => by
    rw [heq ht]
    exact hg t ht)
  refine ⟨heq, ?_, ?_, ⟨C, hC, ?_⟩, forcing_displacement forcing hT heq hg hp hs⟩
  · have hi : AnalyticAt ℝ (fun z : Plane => (z, T)) (0, u 0) :=
      analyticAt_id.prod analyticAt_const
    exact ((hp T (right_mem_Icc.mpr hT.le)).comp_of_eq hi rfl).sub analyticAt_snd
  · apply nearby_valid variation hT
    filter_upwards [hs, hnear] with z hz hreg
    refine ⟨hz.1, hz.2, fun t ht => ?_⟩
    filter_upwards [(hreg t ht).2.eventually_analyticAt.filter_mono nhdsWithin_le_nhds]
      with p h
    exact smooth_of_analytic h
  · exact hnear.mono fun _ hz t ht => (hz t ht).1

end Periodic
