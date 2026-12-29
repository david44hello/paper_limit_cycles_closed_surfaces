-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
public import Periodic.AnalyticODE
public import Periodic.PiecewiseShift
@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Periodic

/-- The state derivative is continuous along the trajectory, so the exponential
weight in the variation of constants formula has strictly positive integral. -/
private theorem positive_forcing_integral {f : Scalar} {a b : ℝ} {v : ℝ → ℝ}
    (hab : a < b) (hv : ContinuousOn v (Icc a b))
    (hf : ∀ t ∈ Icc a b, AnalyticAt ℝ (Function.uncurry f) (t, v t)) :
    0 < ∫ t in a..b, exp (∫ s in t..b, deriv (f s) (v s)) := by
  have hg : ContinuousOn (fun t => (t, v t)) (Icc a b) := continuousOn_id.prodMk hv
  have hd : ContinuousOn (fun t => fderiv ℝ (Function.uncurry f) (t, v t) (0, 1))
      (Icc a b) := by
    intro t ht
    have h : ContinuousAt (fun z => fderiv ℝ (Function.uncurry f) z (0, 1)) (t, v t) :=
      (hf t ht).fderiv.continuousAt.clm_apply continuousAt_const
    exact h.comp_continuousWithinAt_of_eq (hg t ht) rfl
  have hc : ContinuousOn (fun t => deriv (f t) (v t)) (Icc a b) := by
    refine hd.congr ?_
    intro t ht
    have h : HasDerivAt (fun x => (t, x)) (0, 1) (v t) :=
      (hasDerivAt_const _ t).prodMk (hasDerivAt_id' _)
    exact ((hf t ht).differentiableAt.hasFDerivAt.comp_hasDerivAt (v t) h).deriv
  have hi : MeasureTheory.IntegrableOn (fun t => deriv (f t) (v t)) (uIcc a b) := by
    rw [uIcc_of_le hab.le]
    exact hc.integrableOn_Icc
  have he := Real.continuous_exp.comp_continuousOn
    (intervalIntegral.continuousOn_primitive_interval_left hi)
  rw [uIcc_of_le hab.le] at he
  exact intervalIntegral.integral_pos hab he (fun _ _ => (exp_pos _).le)
    ⟨a, left_mem_Icc.mpr hab.le, exp_pos _⟩

/-- The terminal value of a leg depends analytically on the constant forcing
and the initial value. Its forcing derivative at zero is strictly positive. -/
theorem legAnalytic (ode : AnalyticODE) (forcing : ForcingFormula) :
    PiecewiseShift.AnalyticLegIVP := by
  intro Ω f a b u hΩ hab hu hgraph hf
  let F : TwoParameters := fun p t y => f t y + p.1
  have hzero : F 0 = f := by funext t y; simp [F]
  have hF : ∀ t ∈ Icc a b, AnalyticAt ℝ (jointField F) (0, t, u t) := by
    intro t ht
    have hp : AnalyticAt ℝ (fun z : Plane × Plane => z.1.1) (0, t, u t) :=
      analyticAt_fst.comp analyticAt_fst
    have hs : AnalyticAt ℝ (fun z : Plane × Plane => z.2) (0, t, u t) := analyticAt_snd
    exact ((hf t ht).comp_of_eq hs rfl).add hp
  obtain ⟨U, hU⟩ := ode F a b hab
  obtain ⟨heq, han, hsol⟩ := hU u (by rwa [hzero]) hF
  -- Restrict the parameter pair to the forcing axis, keeping the initial value free.
  let embed : Plane → Plane × ℝ := fun z => ((z.1, 0), z.2)
  have hembed : AnalyticAt ℝ embed (0, u a) :=
    (analyticAt_fst.prod analyticAt_const).prod analyticAt_snd
  let V : Plane → ℝ → ℝ := fun z => U (z.1, 0) z.2
  have hV : ∀ t ∈ Icc a b, AnalyticAt ℝ (Function.uncurry V) ((0, u a), t) := by
    intro t ht
    have h : AnalyticAt ℝ (fun z : Plane × ℝ => (embed z.1, z.2)) ((0, u a), t) :=
      (hembed.comp (f := Prod.fst) (x := (((0 : ℝ), u a), t)) analyticAt_fst).prod analyticAt_snd
    exact (han t ht).comp_of_eq h rfl
  have hnear : ∀ᶠ z : Plane in 𝓝 (0, u a),
      V z a = z.2 ∧ Solves (fun t y => f t y + z.1) a b (V z) :=
    hembed.continuousAt.tendsto.eventually hsol
  -- Compactness makes the neighborhood of initial data uniform in time.
  have hstay : ∀ᶠ z : Plane in 𝓝 (0, u a), ∀ t ∈ Icc a b, (t, V z t) ∈ Ω := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have h : ContinuousAt (fun z : Plane × ℝ => (z.2, V z.1 z.2)) ((0, u a), t) :=
      continuousAt_snd.prodMk (hV t ht).continuousAt
    apply h.eventually_mem
    apply hΩ.mem_nhds
    change (t, U 0 (u a) t) ∈ Ω
    rw [heq ht]
    exact hgraph t ht
  have hb := right_mem_Icc.mpr hab.le
  refine ⟨fun z => V z b, heq hb, ?_, ?_, ?_⟩
  · have h : AnalyticAt ℝ (fun z : Plane => (z, b)) (0, u a) :=
      analyticAt_id.prod analyticAt_const
    exact (hV b hb).comp_of_eq h rfl
  · filter_upwards [hnear, hstay] with z hz hdom
    exact ⟨V z, hz.1, rfl, hdom, hz.2⟩
  · -- Differentiate the same family with the initial value fixed.
    let w : Scalar := fun p => V (p, u a)
    have hwf : ∀ t ∈ Icc a b, AnalyticAt ℝ (Function.uncurry f) (t, w 0 t) := by
      intro t ht
      change AnalyticAt ℝ (Function.uncurry f) (t, U 0 (u a) t)
      rw [heq ht]
      exact hf t ht
    have hwa : ∀ t ∈ Icc a b, AnalyticAt ℝ (Function.uncurry w) (0, t) := by
      intro t ht
      have h : AnalyticAt ℝ (fun z : Plane => ((z.1, u a), z.2)) (0, t) :=
        (analyticAt_fst.prod analyticAt_const).prod analyticAt_snd
      exact (hV t ht).comp_of_eq h rfl
    have hw : ∀ᶠ p : ℝ in 𝓝 0, w p a = u a ∧ Solves (fun t y => f t y + p) a b (w p) := by
      have h : ContinuousAt (fun p : ℝ => (p, u a)) 0 := by fun_prop
      exact h.tendsto.eventually hnear
    change 0 < deriv (fun p => w p b) 0
    rw [forcing f a b (u a) w hab hwf hwa hw]
    exact positive_forcing_integral hab
      (fun t ht => (hw.self_of_nhds.2 t ht).continuousAt.continuousWithinAt) hwf

end Periodic
