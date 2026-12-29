-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
public import Periodic.AnalyticODE
@[expose] public section
noncomputable section
open Real Set Filter Topology MeasureTheory
namespace Periodic

section CoordinateDerivatives

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : Plane → E} {p t : ℝ}

private theorem alongFirst (hg : AnalyticAt ℝ g (p, t)) :
    HasDerivAt (fun r => g (r, t)) (fderiv ℝ g (p, t) (1, 0)) p :=
  hg.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq p
    ((hasDerivAt_id' p).prodMk (hasDerivAt_const p t)) rfl

private theorem alongSecond (hg : AnalyticAt ℝ g (p, t)) :
    HasDerivAt (fun s => g (p, s)) (fderiv ℝ g (p, t) (0, 1)) t :=
  hg.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq t
    ((hasDerivAt_const t p).prodMk (hasDerivAt_id' t)) rfl

end CoordinateDerivatives

/-- Symmetry of the second differential exchanges differentiation in time
and differentiation in the forcing parameter. -/
private theorem swapMixed {w : Scalar} {p t d : ℝ}
    (hw : AnalyticAt ℝ (Function.uncurry w) (p, t))
    (hd : HasDerivAt (fun r => deriv (w r) t) d p) :
    HasDerivAt (fun s => deriv (fun r => w r s) p) d t := by
  have hp : HasDerivAt (fun r => fderiv ℝ (Function.uncurry w) (r, t) (0, 1)) d p := by
    refine hd.congr_of_eventuallyEq ?_
    have hline := ((hasDerivAt_id' p).prodMk (hasDerivAt_const p t)).continuousAt
    filter_upwards [hline.eventually hw.eventually_analyticAt] with r hr
    exact (alongSecond hr).deriv.symm
  have hpt := (alongFirst hw.fderiv).clm_apply (hasDerivAt_const p ((0, 1) : Plane))
  have htp := (alongSecond hw.fderiv).clm_apply (hasDerivAt_const t ((1, 0) : Plane))
  simp only [map_zero, add_zero] at hpt htp
  rw [hp.unique hpt, hw.contDiffAt.isSymmSndFDerivAt_of_omega.eq (1, 0) (0, 1)]
  refine htp.congr_of_eventuallyEq ?_
  have hline := ((hasDerivAt_const t p).prodMk (hasDerivAt_id' t)).continuousAt
  filter_upwards [hline.eventually hw.eventually_analyticAt] with s hs
  exact (alongFirst hs).deriv

/-- The integrating factor is normalized to one at the terminal time. -/
private theorem terminalVariation {a b : ℝ} {q y : ℝ → ℝ} (hab : a ≤ b)
    (hq : ContinuousOn q (Icc a b)) (ha : y a = 0)
    (hy : ∀ t ∈ Icc a b, HasDerivAt y (q t * y t + 1) t) :
    y b = ∫ t in a..b, exp (∫ s in t..b, q s) := by
  let m := fun t => exp (∫ s in t..b, q s)
  have hm : ContinuousOn m (Icc a b) := by
    have hqu : ContinuousOn q (uIcc a b) := by rwa [uIcc_of_le hab]
    simpa only [uIcc_of_le hab] using
      (intervalIntegral.continuousOn_primitive_interval_left
        (μ := volume) hqu.integrableOn_Icc).rexp
  have hprod : ∀ t ∈ Ioo a b, HasDerivAt (m * y) (m t) t := by
    intro t ht
    have hint : IntervalIntegrable q volume t b :=
      (hq.mono (Icc_subset_Icc_left ht.1.le)).intervalIntegrable_of_Icc ht.2.le
    have hmq := intervalIntegral.integral_hasDerivAt_left hint
      ((hq.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hq.continuousAt (Icc_mem_nhds ht.1 ht.2))
    have hmt : HasDerivAt m (m t * -q t) t := hmq.exp
    convert hmt.mul (hy t (Ioo_subset_Icc_self ht)) using 1
    ring
  have hcont : ContinuousOn y (Icc a b) := fun t ht => (hy t ht).continuousAt.continuousWithinAt
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hm.mul hcont)
    hprod (hm.intervalIntegrable_of_Icc hab)
  simpa [m, ha] using h.symm

/-- The derivative of the terminal value with respect to an additive forcing
is the integral of the scalar variational propagator. -/
theorem forcing_formula : ForcingFormula := by
  intro f a b x w hab hf hw hsol
  let q := fun t => deriv (f t) (w 0 t)
  let y := fun t => deriv (fun p => w p t) 0
  have hq : ContinuousOn q (Icc a b) := by
    have hc : ContinuousOn (fun t => fderiv ℝ (Function.uncurry f) (t, w 0 t) (0, 1))
        (Icc a b) := by
      intro t ht
      have hgraph : ContinuousAt (fun s => (s, w 0 s)) t :=
        continuousAt_id.prodMk (alongSecond (hw t ht)).continuousAt
      exact (((hf t ht).fderiv.continuousAt.comp_of_eq hgraph rfl).clm_apply
        continuousAt_const).continuousWithinAt
    exact hc.congr fun t ht => (alongSecond (hf t ht)).deriv
  have ha : y a = 0 := by
    have he : (fun p => w p a) =ᶠ[𝓝 0] fun _ => x := hsol.mono fun _ h => h.1
    exact he.deriv_eq.trans (hasDerivAt_const (0 : ℝ) x).deriv
  apply terminalVariation (q := q) (y := y) hab.le hq ha
  intro t ht
  apply swapMixed (hw t ht)
  have hp : HasDerivAt (fun p => w p t) (y t) 0 :=
    (alongFirst (hw t ht)).differentiableAt.hasDerivAt
  have hz : HasDerivAt (f t) (q t) (w 0 t) :=
    (alongSecond (hf t ht)).differentiableAt.hasDerivAt
  refine ((hz.comp 0 hp).add (hasDerivAt_id' (0 : ℝ))).congr_of_eventuallyEq ?_
  filter_upwards [hsol] with p hp'
  exact (hp'.2 t ht).deriv

end Periodic
