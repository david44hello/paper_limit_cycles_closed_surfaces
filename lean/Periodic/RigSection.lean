-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
public import Periodic.LocalCycle
public import Periodic.Flow
public import Periodic.Transfer
@[expose] public section
noncomputable section
open Real Set Filter Topology Metric

namespace Periodic

open PolygonFlow Stability RigidPath

variable {n d : ℕ} {A : Fin (n+1) → Scalar} {ε : ℝ} {u : ℝ → ℝ}

/-- Spatial differentiation is evaluation of the joint derivative on the vertical unit vector. -/
private theorem analytic_spatial {f : Scalar} {z : Plane}
    (hf : AnalyticAt ℝ (Function.uncurry f) z) :
    AnalyticAt ℝ (Function.uncurry (dx f)) z := by
  let ev : (Plane →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (0,1)
  apply ((ev.analyticAt _).comp hf.fderiv).congr
  filter_upwards [hf.eventually_analyticAt] with p hp
  have h : HasDerivAt (fun x => (p.1,x)) (0,1) p.2 :=
    (hasDerivAt_const _ p.1).prodMk (hasDerivAt_id' _)
  exact (hp.differentiableAt.hasFDerivAt.comp_hasDerivAt p.2 h).deriv.symm

private theorem smooth_of_analytic {f : Scalar} {z : Plane}
    (hf : AnalyticAt ℝ (Function.uncurry f) z) : Smooth f z.1 z.2 := by
  have h : AnalyticAt ℝ (fun x => (z.1,x)) z.2 := analyticAt_const.prod analyticAt_id
  exact ⟨hf.continuousAt, (analytic_spatial hf).continuousAt, (hf.comp h).contDiffAt⟩

/-- A compact neighborhood of the graph stays inside the polar chart and gives
a common bound for both spatial derivatives throughout the turn. -/
private theorem polar_tube (hA : ∀ j, Deg 1 d (A j))
    (hu : Solves (F A ε) 0 turn u) (hwin : ∀ t, 0 < 1+ε*u t) :
    ∃ K r M, Tube (F A ε) 0 turn u K r M ∧
      ∀ t ∈ Icc 0 turn, ∀ y, |y-u t| ≤ r → 0 < 1+ε*y := by
  let f := F A ε
  let graph : ℝ → Plane := fun t => (t,u t)
  let D := {z : Plane | 0 < 1+ε*z.2}
  have hD : IsOpen D := isOpen_lt continuous_const (by fun_prop)
  have hc : ContinuousOn u (Icc 0 turn) :=
    fun t ht => (hu t ht).continuousAt.continuousWithinAt
  have hg : IsCompact (graph '' Icc 0 turn) :=
    isCompact_Icc.image_of_continuousOn (continuousOn_id.prodMk hc)
  have hsub : graph '' Icc 0 turn ⊆ D := by
    rintro _ ⟨t, _, rfl⟩
    exact hwin t
  obtain ⟨r,hr,hin⟩ := hg.exists_cthickening_subset_open hD hsub
  let C := cthickening r (graph '' Icc 0 turn)
  have hmem (t) (ht : t ∈ Icc 0 turn) (y) (hy : |y-u t| ≤ r) : (t,y) ∈ C := by
    have hdist : dist (t,y) (graph t) ≤ r := by
      simpa [graph, Prod.dist_eq, Real.dist_eq, hr.le] using hy
    exact mem_cthickening_of_dist_le _ _ _ _ ⟨t,ht,rfl⟩ hdist
  have ha (z : Plane) (hz : z ∈ C) : AnalyticAt ℝ (Function.uncurry f) z := by
    have h : AnalyticAt ℝ (fun p : Plane => (ε,p)) z := analyticAt_const.prod analyticAt_id
    exact (analyticF hA ε z.1 z.2 (hin hz)).comp h
  have hd : ContinuousOn (fun p : Plane => (dx f p.1 p.2, dxx f p.1 p.2)) C := by
    intro p hp
    have h := analytic_spatial (ha p hp)
    exact (h.continuousAt.prodMk (analytic_spatial h).continuousAt).continuousWithinAt
  obtain ⟨B,hB⟩ := hg.cthickening.exists_bound_of_continuousOn hd
  let K := fun _ : ℝ => max B 0
  refine ⟨K,r,∫ t in (0:ℝ)..turn, K t,
    ⟨turn_pos,hr,hc,continuousOn_const,fun _ _ => le_max_right _ _,le_rfl,?_⟩,
    fun t ht y hy => hin (hmem t ht y hy)⟩
  intro t ht y hy
  have hp := hmem t ht y hy
  have hb := (hB (t,y) hp).trans (le_max_left B 0)
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hb
  exact ⟨smooth_of_analytic (ha _ hp), max_le_iff.mp hb⟩

/-- Nearby initial values have solutions on the full interval. The tracking estimate
keeps all intermediate radii positive, and uniqueness identifies their endpoints. -/
private theorem nearby_polar_solutions (hA : ∀ j, Deg 1 d (A j))
    (hu : Solves (F A ε) 0 turn u) (hwin : ∀ t, 0 < 1+ε*u t) :
    Ready (F A ε) 0 turn u ∧
      ∀ᶠ y in 𝓝 (u 0), ∃ v, Solves (F A ε) 0 turn v ∧ v 0 = y ∧
        v turn = terminalMap (F A ε) 0 turn y ∧ ∀ t ∈ Icc 0 turn, 0 < 1+ε*v t := by
  obtain ⟨K,r,M,ht,hpos⟩ := polar_tube hA hu hwin
  have hready := tube_ready ht hu (fun _ _ => by simpa using ht.rpos)
  let f := F A ε
  have hsmall : ∀ᶠ y in 𝓝 (u 0), deviation f f 0 turn u y M < r := by
    have hc : ContinuousAt (fun y => deviation f f 0 turn u y M) (u 0) := by
      unfold deviation
      fun_prop
    exact hc.eventually (gt_mem_nhds (by simpa [deviation, errorSize] using ht.rpos))
  refine ⟨hready, ?_⟩
  filter_upwards [hsmall] with y hy
  obtain ⟨v,hv,h₀,hclose,_⟩ := track ht hready y hy
  refine ⟨v,hv.1,h₀,?_,fun t h => hpos t h _ ((hclose t h).trans hy.le)⟩
  rw [← h₀, ready_unique turn_pos hv]

private def ray (ε x : ℝ) : Plane := (√(1+ε*x),0)

private theorem scale_ray (hε : 0 < ε) {x : ℝ} (hx : 0 < 1+ε*x) :
    scale ε (ray ε x).1 (ray ε x).2 = x := by
  simpa [ray] using scale_polar hε hx.le 0

private theorem ray_injective (hε : 0 < ε) :
    InjOn (ray ε) {x | 0 < 1+ε*x} := by
  intro x hx y hy he
  have h := congrArg (fun p : Plane => scale ε p.1 p.2) he
  exact (scale_ray hε hx).symm.trans (h.trans (scale_ray hε hy))

/-- On the positive ray the vertical velocity is the radius, while the
derivative of the section has strictly positive horizontal component. -/
private theorem ray_transverse (G : Scalar) (hε : 0 < ε) {x : ℝ}
    (hx : 0 < 1+ε*x) : Transverse (rigid G) (ray ε) x := by
  have ha : HasDerivAt (fun y => 1+ε*y) ε x := (hasDerivAt_const_mul ε).const_add 1
  have hd : HasDerivAt (ray ε) (ε / (2 * √(1+ε*x)),0) x :=
    (ha.sqrt hx.ne').prodMk (hasDerivAt_const _ (0:ℝ))
  constructor
  · have hc : ContDiffAt ℝ 2 (fun y => 1+ε*y) x := by fun_prop
    exact (hc.sqrt hx.ne').prodMk contDiffAt_const
  · rw [hd.deriv]
    simp only [ray, rigid, zero_mul, add_zero, sub_zero]
    have hr := sqrt_pos.mpr hx
    exact (mul_pos (div_pos hε (mul_pos two_pos hr)) hr).ne'

/-- The square of the radius recovers the initial coordinate of any point
on the section. Equality would then force the angle to have cosine one. -/
private theorem no_ray_hit (hε : 0 < ε) {t : ℝ} (ht : t ∈ Ioo 0 turn)
    (hpos : 0 < 1+ε*u t) :
    radial (fun s => √(1+ε*u s)) t ∉ ray ε '' {y | 0 < 1+ε*y} := by
  rintro ⟨y,hy,he⟩
  have h := congrArg (fun p : Plane => scale ε p.1 p.2) he
  have hyu : y = u t := (scale_ray hε hy).symm.trans (h.trans (scale_polar hε hpos.le t))
  subst y
  have hcos : cos t = 1 := by
    apply mul_left_cancel₀ (sqrt_pos.mpr hpos).ne'
    rw [mul_one]
    exact (congrArg Prod.fst he).symm
  exact ht.1.ne' ((cos_eq_one_iff_of_lt_of_lt
    ((neg_neg_of_pos two_pi_pos).trans ht.1) ht.2).mp hcos)

/-- The polar lift only needs the scalar differential equation at the time
under consideration, including the endpoints of a finite trajectory. -/
private theorem polar_derivative (hε : 0 < ε) {t : ℝ}
    (hu : HasDerivAt u (F A ε t (u t)) t) (hpos : 0 < 1+ε*u t) :
    HasDerivAt (radial (fun s => √(1+ε*u s)))
      (rigid (R A ε) (radial (fun s => √(1+ε*u s)) t)) t := by
  let r := fun s => √(1+ε*u s)
  have hr : HasDerivAt r (r t * R A ε (r t * cos t) (r t * sin t)) t := by
    convert ((hu.const_mul ε).const_add 1).sqrt hpos.ne' using 1
    symm
    rw [div_eq_iff (mul_pos two_pos (sqrt_pos.mpr hpos)).ne', mul_F A hε hpos.le t]
    dsimp [r]
    linear_combination
      -2 * R A ε (√(1+ε*u t)*cos t) (√(1+ε*u t)*sin t) * sq_sqrt hpos.le
  convert! (hr.mul (hasDerivAt_cos t)).prodMk (hr.mul (hasDerivAt_sin t)) using 1
  apply Prod.ext <;> simp only [rigid, radial, r] <;> ring

/-- One full turn gives the first passage between the two points on the ray. -/
private theorem polar_passage (hε : 0 < ε) {G : Scalar}
    (hpos : ∀ t ∈ Icc 0 turn, 0 < 1+ε*u t)
    (hpath : ∀ t ∈ Icc 0 turn, HasDerivAt (radial (fun s => √(1+ε*u s)))
      (rigid G (radial (fun s => √(1+ε*u s)) t)) t) :
    Passage (rigid G) (ray ε (u 0)) (ray ε (u turn)) (ray ε '' {y | 0 < 1+ε*y})
      (radial (fun s => √(1+ε*u s)) '' Icc 0 turn) := by
  refine ⟨turn,radial (fun s => √(1+ε*u s)),turn_pos,?_,?_,
    fun t ht => (hpath t ht).hasDerivWithinAt,
    fun t ht => no_ray_hit hε ht (hpos t (Ioo_subset_Icc_self ht)),rfl⟩
  · simp [radial, ray]
  · simp [radial, ray, turn]

/-- A nonzero scalar exponent makes the return to the positive ray a simple
fixed point, so the lifted periodic orbit is an isolated limit cycle. -/
theorem rigid_path_isolated (simple : SimpleSection) (variation : Stability.FirstVariation)
    {n d : ℕ} {A : Fin (n+1) → Scalar} (hA : ∀ j, Deg 1 d (A j))
    {ε : ℝ} (hε : 0 < ε) {u : ℝ → ℝ} (hp : Function.Periodic u turn)
    (hu : ∀ t, HasDerivAt u (RigidPath.F A ε t (u t)) t)
    (hwin : ∀ t, 0 < 1+ε*u t) (hne : exponent (RigidPath.F A ε) turn u ≠ 0) :
    LimitCycle (rigid (RigidPath.R A ε)) (range (radial (fun t => √(1+ε*u t)))) := by
  obtain ⟨hready,hnear⟩ := nearby_polar_solutions hA (fun t _ => hu t) hwin
  have hperiod : u turn = u 0 := by simpa using hp 0
  have hfield : ContDiff ℝ 1 (rigid (R A ε)) := by
    have hd := RigidPath.fieldDeg hA ε
    exact contDiff_iff_contDiffAt.mpr fun z =>
      ((hd.1.analytic z).prod (hd.2.analytic z)).contDiffAt
  refine simple (rigid (R A ε)) (ray ε) {y | 0 < 1+ε*y} (u 0)
    (terminalMap (F A ε) 0 turn) (exp (exponent (F A ε) turn u)) _
    hfield (isOpen_lt continuous_const (by fun_prop)) (hwin 0) (ray_injective hε)
    (ray_transverse _ hε (hwin 0)) ((ready_unique turn_pos hready).trans hperiod)
    (variation _ _ _ turn_pos u hready) (exp_pos _)
    (fun he => hne (exp_injective (he.trans exp_zero.symm))) ?_ ?_
  · filter_upwards [hnear] with y hy
    obtain ⟨v,hv,h₀,hend,hpos⟩ := hy
    have hpass := polar_passage hε hpos fun t ht =>
      polar_derivative hε (hv t ht) (hpos t ht)
    rw [h₀, hend] at hpass
    exact ⟨_,hpass⟩
  · have hpath := RigidPath.isPath hε hu hwin
    have hper := (RigidPath.leastPeriod hp hwin).2.1
    have himage := hper.image_Icc turn_pos 0
    rw [zero_add] at himage
    have hpass := polar_passage hε (fun t _ => hwin t) (fun t _ => hpath t)
    rw [hperiod, himage] at hpass
    exact hpass

end Periodic
