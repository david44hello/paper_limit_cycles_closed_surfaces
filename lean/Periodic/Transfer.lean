-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Endpoint
public import Periodic.Clamp
public import Periodic.VariableBound
@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Periodic

namespace Stability
open MeasureTheory

variable {a b r M : ℝ} {u K : ℝ → ℝ} {f g : Scalar}

theorem Ready.dx_cont (hu : Ready f a b u) :
    ContinuousOn (fun t => dx f t (u t)) (Icc a b) := by
  intro t ht
  exact ((ready_smooth hu ht).2.1.comp (f := fun s => (s,u s))
    (continuousAt_id.prodMk (hu.1 t ht).continuousAt)).continuousWithinAt

theorem derivative_error (ht : Tube f a b u K r M) (hu : Ready g a b u)
    {v : ℝ → ℝ} (hv : Ready f a b v) {D : ℝ} (hD : D < r)
    (he : ∀ t ∈ Icc a b, |v t-u t| ≤ D) :
    |logDerivative f a b v - logDerivative g a b u| ≤
      M*D + errorSize (dx f) (dx g) a b u := by
  let e := fun t => |dx f t (u t) - dx g t (u t)|
  have hu' : ContinuousOn (fun t => dx f t (u t)) (Icc a b) := by
    intro t h
    have hf := (ht.bound t h (u t) (by simpa using ht.rpos.le)).1.2.1
    exact (hf.comp (f := fun s => (s,u s)) (continuousAt_id.prodMk (hu.1 t h).continuousAt)).continuousWithinAt
  have hi : IntervalIntegrable e volume a b :=
    (hu'.sub hu.dx_cont).abs.intervalIntegrable_of_Icc ht.ab.le
  have hk : IntervalIntegrable (fun t => K t * D) volume a b :=
    (ht.kc.mul continuousOn_const).intervalIntegrable_of_Icc ht.ab.le
  have hnon := (abs_nonneg _).trans (he a (left_mem_Icc.mpr ht.ab.le))
  unfold logDerivative
  rw [← intervalIntegral.integral_sub (hv.dx_cont.intervalIntegrable_of_Icc ht.ab.le)
    (hu.dx_cont.intervalIntegrable_of_Icc ht.ab.le), ← Real.norm_eq_abs]
  apply le_trans (intervalIntegral.norm_integral_le_of_norm_le ht.ab.le _ (hk.add hi))
  · rw [intervalIntegral.integral_add hk hi,intervalIntegral.integral_mul_const]
    exact add_le_add_left (mul_le_mul_of_nonneg_right ht.km hnon) _
  refine ae_of_all _ fun t ht' => ?_
  have h := Ioc_subset_Icc_self ht'
  rw [Real.norm_eq_abs]
  exact (abs_sub_le _ (dx f t (u t)) _).trans (add_le_add_left
    ((dx_lip ht h ((he t h).trans hD.le)).trans
      (mul_le_mul_of_nonneg_left (he t h) (ht.kn t h))) _)

/-- A small integrated error prevents exit and bounds the difference of
the logarithms of the two first variations. -/
theorem track (ht : Tube f a b u K r M) (hu : Ready g a b u) (x : ℝ)
    (hh : deviation f g a b u x M < r) :
    ∃ v, Ready f a b v ∧ v a = x ∧
      (∀ t ∈ Icc a b, |v t-u t| ≤ deviation f g a b u x M) ∧
      |logDerivative f a b v - logDerivative g a b u| ≤
        M * deviation f g a b u x M + errorSize (dx f) (dx g) a b u := by
  obtain ⟨v,hv,hx⟩ := clamped_exists ht x
  let e := fun t => |f t (u t) - g t (u t)|
  have hc : ContinuousOn e (Icc a b) := by
    intro t h
    have ha := (continuousAt_id.prodMk (hu.1 t h).continuousAt :
      ContinuousAt (fun s => (s,u s)) t)
    have hf := (ht.bound t h (u t) (by simpa using ht.rpos.le)).1.1
    exact ((hf.comp (f := fun s => (s,u s)) ha).sub ((ready_smooth hu h).1.comp (f := fun s => (s,u s)) ha)).abs.continuousWithinAt
  have hd (t) (h : t ∈ Icc a b) : HasDerivAt (v-u)
      (Clamped f u r t (v t)-g t (u t)) t := (hv t h).sub (hu.1 t h)
  have hbound (t) (ho : t ∈ Ioo a b) : |deriv (v-u) t| ≤ K t * |(v-u) t| + e t := by
    have h := Ioo_subset_Icc_self ho
    rw [(hd t h).deriv]
    exact (abs_sub_le _ (f t (u t)) _).trans (add_le_add_left (clamped_lip ht h (v t)) _)
  have hnear := variable_bound ht.ab ht.kc ht.kn ht.km hc (fun _ _ => abs_nonneg _)
    (fun t h => (hd t h).differentiableAt.differentiableWithinAt) hbound
  simp only [Pi.sub_apply,hx] at hnear
  have hclose (t) (h : t ∈ Icc a b) : |v t-u t| < r := (hnear t h).trans_lt hh
  have hs : Solves f a b v := by
    intro t h
    obtain ⟨hl,hr⟩ := abs_lt.mp (hclose t h)
    simpa only [Clamped,min_eq_left (show v t ≤ u t+r by linarith),
      max_eq_right (show u t-r ≤ v t by linarith)] using hv t h
  have hready := tube_ready ht hs hclose
  exact ⟨v,hready,hx,hnear,derivative_error ht hu hready hh hnear⟩

end Stability

end Periodic
