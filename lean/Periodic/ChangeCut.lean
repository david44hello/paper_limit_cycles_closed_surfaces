-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
public import Periodic.Flow
public import Periodic.Extension
public import Periodic.Ordering
@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Periodic.ChangeCut

variable {f : Scalar} {b : ℝ} {u v w : ℝ → ℝ}

/-- At the cut, the left derivative comes from translating the interval ending at
`b + turn`. The two closed intervals together contain a neighborhood of the cut. -/
private theorem hasDerivAt_cut {d : ℝ} (hv : Function.Periodic v turn)
    (h₀ : HasDerivWithinAt v d (Icc b (b + turn)) b)
    (h₁ : HasDerivWithinAt v d (Icc b (b + turn)) (b + turn)) :
    HasDerivAt v d b := by
  have hlt := sub_lt_self b turn_pos
  have hgt := lt_add_of_pos_right b turn_pos
  have hmap : MapsTo (fun t => t + turn) (Icc (b - turn) b) (Icc b (b + turn)) :=
    fun _ ht => ⟨sub_le_iff_le_add.mp ht.1, add_le_add_left ht.2 turn⟩
  have hleft : HasDerivWithinAt v d (Icc (b - turn) b) b := by
    have hd := h₁.comp b ((hasDerivAt_id' b).add_const turn).hasDerivWithinAt hmap
    have heq : v ∘ (fun t => t + turn) = v := funext hv
    simpa only [mul_one, heq] using hd
  apply (hleft.union h₀).hasDerivAt
  rw [Icc_union_Icc_eq_Icc hlt.le hgt.le]
  exact Icc_mem_nhds hlt hgt

/-- The scalar variational exponent can be computed over a full turn from any cut. -/
theorem exponent_eq_integral (hf : ∀ z, Function.Periodic (fun t => f t z) turn)
    (hv : Function.Periodic v turn) (b : ℝ) :
    exponent f turn v = ∫ t in b..b + turn, deriv (f t) (v t) := by
  have hp : Function.Periodic (fun t => deriv (f t) (v t)) turn := by
    intro t
    have heq : f (t + turn) = f t := funext fun z => hf z t
    simp only [heq, hv t]
  simpa only [exponent, zero_add] using hp.intervalIntegral_add_eq 0 b

/-- A positive solution closing at an arbitrary cut extends to the whole line.
The exponent at angle zero is the given nonzero integral over the original turn. -/
theorem extend_from_cut (hf : ∀ z, Function.Periodic (fun t => f t z) turn)
    (hu : ∀ t ∈ Icc b (b + turn), 0 < u t ∧
      HasDerivWithinAt u (f t (u t)) (Icc b (b + turn)) t)
    (hc : u (b + turn) = u b)
    (hne : (∫ t in b..b + turn, deriv (f t) (u t)) ≠ 0) :
    ∃ v : ℝ → ℝ, Function.Periodic v turn ∧ (∀ t, 0 < v t) ∧
      (∀ t, HasDerivAt v (f t (v t)) t) ∧ v b = u b ∧ exponent f turn v ≠ 0 := by
  let v := u ∘ toIcoMod turn_pos b
  have hv : Function.Periodic v turn := (toIcoMod_periodic turn_pos b).comp u
  have hb : b ≤ b + turn := le_add_of_nonneg_right turn_pos.le
  have heq : EqOn v u (Icc b (b + turn)) := by
    intro t ht
    rcases ht.2.eq_or_lt with rfl | hlt
    · exact (hv b).trans ((congrArg u (toIcoMod_apply_left turn_pos b)).trans hc.symm)
    · exact congrArg u ((toIcoMod_eq_self turn_pos).mpr ⟨ht.1, hlt⟩)
  have hwithin : ∀ t ∈ Icc b (b + turn),
      HasDerivWithinAt v (f t (v t)) (Icc b (b + turn)) t := by
    intro t ht
    rw [heq ht]
    exact (hu t ht).2.congr_of_mem (fun _ hs => heq hs) ht
  have hd : ∀ t ∈ Ico b (b + turn), HasDerivAt v (f t (v t)) t := by
    intro t ht
    have ht' := hwithin t ⟨ht.1, ht.2.le⟩
    rcases ht.1.eq_or_lt with rfl | hlt
    · have hend := hwithin (b + turn) (right_mem_Icc.mpr hb)
      rw [hv b, show f (b + turn) (v b) = f b (v b) from hf (v b) b] at hend
      exact hasDerivAt_cut hv ht' hend
    · exact ht'.hasDerivAt (Icc_mem_nhds hlt ht.2)
  refine ⟨v, hv, ?_, ?_, heq (left_mem_Icc.mpr hb), ?_⟩
  · intro t
    have hs := toIcoMod_mem_Ico turn_pos b t
    exact (hu _ ⟨hs.1, hs.2.le⟩).1
  · intro t
    -- Translate both the graph and the equation by the same number of turns.
    let n := toIcoDiv turn_pos b t
    have hs : t - n • turn ∈ Ico b (b + turn) := toIcoMod_mem_Ico turn_pos b t
    have htime : f (t - n • turn) (v t) = f t (v t) := (hf (v t)).sub_zsmul_eq n
    simpa only [(hv.zsmul n).sub_eq, htime] using (hd _ hs).comp_sub_const t (n • turn)
  · rw [exponent_eq_integral hf hv b]
    have hint : (∫ t in b..b + turn, deriv (f t) (v t)) =
        ∫ t in b..b + turn, deriv (f t) (u t) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hb]
      intro t ht
      exact congrArg (deriv (f t)) (heq ht)
    exact hint.trans_ne hne

/-- Strict order at a cut persists at every angle. Start the comparison at the cut
and reduce the elapsed time modulo one turn so that only forward comparison is needed. -/
theorem lt_of_lt_at (ha : ∀ t, ∀ z > 0, AnalyticAt ℝ (Function.uncurry f) (t, z))
    (hv : Function.Periodic v turn) (hp : ∀ t, 0 < v t)
    (hdv : ∀ t, HasDerivAt v (f t (v t)) t)
    (hw : Function.Periodic w turn) (hdw : ∀ t, HasDerivAt w (f t (w t)) t)
    (h : v b < w b) (t : ℝ) : v t < w t := by
  let g : Scalar := fun s => f (s + b)
  have hsol {x : ℝ → ℝ} (hx : ∀ r, HasDerivAt x (f r (x r)) r) :
      Solves g 0 turn (fun s => x (s + b)) :=
    fun s _ => (hx (s + b)).comp_add_const s b
  have hag : ∀ s ∈ Icc 0 turn, AnalyticAt ℝ (Function.uncurry g) (s, v (s + b)) := by
    intro s _
    let shift : Plane → Plane := fun p => (p.1 + b, p.2)
    have hshift : AnalyticAt ℝ shift (s, v (s + b)) :=
      (analyticAt_fst.add analyticAt_const).prod analyticAt_snd
    exact AnalyticAt.comp (f := shift) (x := (s, v (s + b))) (ha _ _ (hp (s + b))) hshift
  obtain ⟨s, hs, hred⟩ := periodic_reduce turn_pos (t - b)
  have hlt := order_paths (hsol hdv) (hsol hdw) hag (by simpa only [zero_add] using h) s hs
  have hv' : v t = v (s + b) := by simpa only [sub_add_cancel] using hred _ (hv.add_const b)
  have hw' : w t = w (s + b) := by simpa only [sub_add_cancel] using hred _ (hw.add_const b)
  rwa [hv', hw']

/-- Distinct positive periodic graphs at the shooting cut are distinct at angle zero. -/
theorem ne_at_zero_of_ne_at (ha : ∀ t, ∀ z > 0, AnalyticAt ℝ (Function.uncurry f) (t, z))
    (hv : Function.Periodic v turn) (hpv : ∀ t, 0 < v t)
    (hdv : ∀ t, HasDerivAt v (f t (v t)) t)
    (hw : Function.Periodic w turn) (hpw : ∀ t, 0 < w t)
    (hdw : ∀ t, HasDerivAt w (f t (w t)) t)
    (h : v b ≠ w b) : v 0 ≠ w 0 := by
  rcases h.lt_or_gt with hlt | hgt
  · exact (lt_of_lt_at ha hv hpv hdv hw hdw hlt 0).ne
  · exact (lt_of_lt_at ha hw hpw hdw hv hdv hgt 0).ne'

end Periodic.ChangeCut
