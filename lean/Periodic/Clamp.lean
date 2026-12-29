-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
public import Periodic.Stability

@[expose] public section
noncomputable section

open Real Set Metric
open scoped NNReal

namespace Periodic.Stability

variable {f : Scalar} {a b r M : ℝ} {u K : ℝ → ℝ}

/-- The mean value bound on a single closed fiber applies both to the field
and to its first derivative in the state variable. -/
private theorem fiber_estimate {g : ℝ → ℝ} {c k x y : ℝ}
    (hg : ∀ z, |z - c| ≤ r → DifferentiableAt ℝ g z ∧ |deriv g z| ≤ k)
    (hx : |x - c| ≤ r) (hy : |y - c| ≤ r) :
    |g x - g y| ≤ k * |x - y| := by
  have h (z : ℝ) (hz : z ∈ closedBall c r) := hg z (by rwa [mem_closedBall, Real.dist_eq] at hz)
  rw [← Real.dist_eq, ← mem_closedBall] at hx hy
  simpa only [Real.norm_eq_abs] using
    (convex_closedBall c r).norm_image_sub_le_of_norm_deriv_le
      (fun z hz => (h z hz).1) (fun z hz => (Real.norm_eq_abs _).trans_le (h z hz).2) hy hx

/-- The second derivative controls the change of the first derivative
between the center and any point of the fiber. -/
theorem dx_lip (ht : Tube f a b u K r M) {t x : ℝ} (hs : t ∈ Icc a b)
    (hx : |x - u t| ≤ r) : |dx f t x - dx f t (u t)| ≤ K t * |x - u t| := by
  refine fiber_estimate ?_ hx (by simpa using ht.rpos.le)
  intro z hz
  have hc := ht.bound t hs z hz
  exact ⟨(hc.1.2.2.derivWithin (m := 1) le_rfl).differentiableAt_one, hc.2.2⟩

private def clip (c r x : ℝ) : ℝ := max (c - r) (min x (c + r))

private theorem clip_mem (hr : 0 ≤ r) (c x : ℝ) : |clip c r x - c| ≤ r := by
  rw [abs_sub_comm, mem_Icc_iff_abs_le]
  exact ⟨le_max_left _ _, max_le ((sub_le_self c hr).trans (le_add_of_nonneg_right hr))
    (min_le_right _ _)⟩

/-- Projection onto the moving fiber is nonexpansive, so the bound for the
state derivative on that fiber controls the clamped field on the whole line. -/
private theorem clamped_lipschitz (ht : Tube f a b u K r M) {t : ℝ} (hs : t ∈ Icc a b) :
    LipschitzWith ⟨K t, ht.kn t hs⟩ (Clamped f u r t) := by
  have hp : LipschitzWith 1 (clip (u t) r) :=
    (LipschitzWith.id.min_const _).const_max _
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hxy : |clip (u t) r x - clip (u t) r y| ≤ |x - y| := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hp.dist_le_mul x y
  rw [Real.dist_eq, Real.dist_eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hxy (ht.kn t hs))
  refine fiber_estimate ?_ (clip_mem ht.rpos.le (u t) x) (clip_mem ht.rpos.le (u t) y)
  intro z hz
  have hc := ht.bound t hs z hz
  exact ⟨hc.1.2.2.differentiableAt (by norm_num), hc.2.1⟩

/-- Since clamping fixes the center, the same Lipschitz bound measures
deviation from the original field along the center curve. -/
theorem clamped_lip (ht : Tube f a b u K r M) {t : ℝ} (hs : t ∈ Icc a b) (x : ℝ) :
    |Clamped f u r t x - f t (u t)| ≤ K t * |x - u t| := by
  have hcenter : Clamped f u r t (u t) = f t (u t) := by
    rw [Clamped, min_eq_left (le_add_of_nonneg_right ht.rpos.le),
      max_eq_right (sub_le_self _ ht.rpos.le)]
  rw [← hcenter, ← Real.dist_eq, ← Real.dist_eq]
  exact (clamped_lipschitz ht hs).dist_le_mul x (u t)

/-- Parameterizing each fiber by displacement from its center gives one
compact rectangle on which to bound the field. -/
private theorem clamped_bounded (ht : Tube f a b u K r M) :
    ∃ B : ℝ, ∀ t ∈ Icc a b, ∀ x, ‖Clamped f u r t x‖ ≤ B := by
  let box := Icc a b ×ˢ Icc (-r) r
  have hu : ContinuousOn (fun p : Plane => u p.1) box :=
    ht.cont.comp continuous_fst.continuousOn (fun _ hp => hp.1)
  have hf : ContinuousOn (fun p : Plane => f p.1 (u p.1 + p.2)) box := by
    intro p hp
    have hd : |u p.1 + p.2 - u p.1| ≤ r := by
      rw [add_sub_cancel_left]
      exact abs_le.mpr hp.2
    exact (ht.bound p.1 hp.1 _ hd).1.1.comp₂_continuousWithinAt
      continuousAt_fst.continuousWithinAt ((hu p hp).add continuousAt_snd.continuousWithinAt)
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hf
  refine ⟨B, fun t hs x => ?_⟩
  simpa only [add_sub_cancel, Clamped, clip] using
    hB (t, clip (u t) r x - u t) ⟨hs, abs_le.mp (clip_mem ht.rpos.le (u t) x)⟩

/-- Extend time by projection before solving on a larger interval. Both
endpoints of the original interval then have two-sided derivatives. -/
theorem clamped_exists (ht : Tube f a b u K r M) (x : ℝ) :
    ∃ y : ℝ → ℝ, Solves (Clamped f u r) a b y ∧ y a = x := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn ht.kc).bddAbove
  obtain ⟨B, hB⟩ := clamped_bounded ht
  let τ : ℝ → ℝ := fun t => projIcc a b ht.ab.le t
  have hτ (t : ℝ) : τ t ∈ Icc a b := (projIcc a b ht.ab.le t).property
  have cτ : Continuous τ := continuous_subtypeVal.comp continuous_projIcc
  let g : Scalar := fun t => Clamped f u r (τ t)
  have hlo : a - 1 < a := sub_lt_self _ zero_lt_one
  have hhi : b < b + 1 := lt_add_one _
  let t₀ : Icc (a - 1) (b + 1) := ⟨a, hlo.le, ht.ab.le.trans hhi.le⟩
  let L := B.toNNReal
  let R := ((L : ℝ) * max (b + 1 - a) (a - (a - 1))).toNNReal
  have hpic : IsPicardLindelof g t₀ x R 0 L C.toNNReal := by
    refine ⟨fun t _ => ?_, fun y _ => ?_, fun t _ y _ => ?_, ?_⟩
    · have hle : K (τ t) ≤ C := hC ⟨τ t, hτ t, rfl⟩
      exact ((clamped_lipschitz ht (hτ t)).weaken
        (NNReal.coe_le_coe.mp (hle.trans (le_coe_toNNReal C)))).lipschitzOnWith
    · have hp : ContinuousOn (fun t => clip (u t) r y) (Icc a b) :=
        (ht.cont.sub continuousOn_const).sup
          (continuousOn_const.inf (ht.cont.add continuousOn_const))
      have hf : ContinuousOn (fun t => Clamped f u r t y) (Icc a b) := by
        intro t hs
        exact (ht.bound t hs _ (clip_mem ht.rpos.le (u t) y)).1.1.comp₂_continuousWithinAt
          continuousWithinAt_id (hp t hs)
      exact (hf.comp_continuous cτ hτ).continuousOn
    · exact (hB (τ t) (hτ t) y).trans (le_coe_toNNReal B)
    · rw [NNReal.coe_zero, sub_zero]
      exact le_coe_toNNReal _
  obtain ⟨y, hy₀, hy⟩ := hpic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨y, fun t hs => ?_, hy₀⟩
  have hl := hlo.trans_le hs.1
  have hr := hs.2.trans_lt hhi
  simpa only [g, τ, projIcc_of_mem ht.ab.le hs] using
    (hy t ⟨hl.le, hr.le⟩).hasDerivAt (Icc_mem_nhds hl hr)

end Periodic.Stability
