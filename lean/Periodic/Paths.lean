-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Periodic

/-- On a bounded forward interval, a sufficiently small initial displacement prevents
the second path from reaching the boundary of the tube around the first. -/
private theorem follows_paths_forward {V : Field} {γ : ℝ → Plane}
    (hV : ContDiff ℝ 1 V) (hγ : IsPath V γ) (T ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ p in 𝓝 (γ 0), ∀ η, IsPath V η → η 0 = p →
      ∀ t ∈ Icc 0 T, dist (η t) (γ t) < ε := by
  have hγc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
  obtain ⟨R, hR⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn
    hγc.continuousOn
  let B := Metric.closedBall (0 : Plane) (ε + R)
  have hB (s : ℝ) (hs : s ∈ Icc 0 T) (z : Plane) (hz : dist z (γ s) ≤ ε) : z ∈ B := by
    apply Metric.mem_closedBall.mpr
    exact (dist_triangle z (γ s) 0).trans (add_le_add hz (by simpa using hR s hs))
  -- A single derivative bound on the enlarged ball controls every pair of path values.
  have hcompact : IsCompact B := isCompact_closedBall _ _
  obtain ⟨K, hK⟩ := hcompact.bddAbove_image
    (hV.continuous_fderiv one_ne_zero).nnNorm.continuousOn
  have hLip : LipschitzOnWith K V B :=
    (convex_closedBall (0 : Plane) (ε + R)).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun z _ => hV.differentiable one_ne_zero z) (fun z hz => hK (mem_image_of_mem _ hz))
  have hsmall : ∀ᶠ p in 𝓝 (γ 0), dist p (γ 0) * exp (K * T) < ε := by
    have hc : Continuous (fun p => dist p (γ 0) * exp (K * T)) := by fun_prop
    exact (hc.tendsto _).eventually (gt_mem_nhds (by simpa using hε))
  filter_upwards [hsmall] with p hp η hη hη0 t ht
  subst p
  have hηc : Continuous η := continuous_iff_continuousAt.mpr fun s => (hη s).continuousAt
  by_contra! hexit
  -- The first exit exists by compactness. Grönwall needs the ball constraint only
  -- strictly before this time, and bounds the distance at the exit itself.
  have hclosed : IsClosed {s | ε ≤ dist (η s) (γ s)} :=
    isClosed_le continuous_const (hηc.dist hγc)
  obtain ⟨u, hu⟩ := (isCompact_Icc.inter_right hclosed).exists_isLeast ⟨t, ht, hexit⟩
  have huT : u ∈ Icc 0 T := hu.1.1
  have hbefore (s : ℝ) (hs : s ∈ Ico 0 u) : s ∈ Icc 0 T :=
    ⟨hs.1, hs.2.le.trans huT.2⟩
  have hηB (s : ℝ) (hs : s ∈ Ico 0 u) : η s ∈ B := by
    apply hB s (hbefore s hs)
    exact le_of_not_ge fun h => hs.2.not_ge (hu.2 ⟨hbefore s hs, h⟩)
  have hγB (s : ℝ) (hs : s ∈ Ico 0 u) : γ s ∈ B :=
    hB s (hbefore s hs) _ (by simpa using hε.le)
  have hbound := dist_le_of_trajectories_ODE_of_mem (v := fun _ => V) (s := fun _ => B)
    (a := 0) (b := u) (fun _ _ => hLip)
    hηc.continuousOn (fun s _ => (hη s).hasDerivWithinAt) hηB
    hγc.continuousOn (fun s _ => (hγ s).hasDerivWithinAt) hγB le_rfl u (right_mem_Icc.mpr huT.1)
  rw [sub_zero] at hbound
  exact (not_lt_of_ge hu.1.2) <| hbound.trans_lt <| lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left huT.2 K.coe_nonneg)) dist_nonneg) hp

/-- Reversing time negates the vector field. -/
private theorem path_reverse_time {V : Field} {γ : ℝ → Plane} (hγ : IsPath V γ) :
    IsPath (fun z => -V z) (fun t => γ (-t)) := by
  intro t
  simpa only [zero_sub] using (hγ (0 - t)).comp_const_sub 0 t

/-- All paths starting sufficiently near the reference point follow the reference
path uniformly on any prescribed compact time interval. -/
theorem follows_paths : ∀ (V : Field) (γ : ℝ → Plane), ContDiff ℝ 1 V → IsPath V γ →
    ∀ a b ε : ℝ, 0 < ε → ∀ᶠ p in 𝓝 (γ 0), ∀ η, IsPath V η → η 0 = p →
      ∀ t ∈ Icc a b, ‖η t - γ t‖ < ε := by
  intro V γ hV hγ a b ε hε
  have hback := follows_paths_forward hV.neg (path_reverse_time hγ) (-a) ε hε
  simp only [neg_zero] at hback
  filter_upwards [follows_paths_forward hV hγ b ε hε, hback] with p hf hb η hη hη0 t ht
  rw [← dist_eq_norm]
  rcases le_total 0 t with h | h
  · exact hf η hη hη0 t ⟨h, ht.2⟩
  · simpa only [neg_neg] using hb _ (path_reverse_time hη) (by simpa using hη0)
      (-t) ⟨neg_nonneg.mpr h, neg_le_neg ht.1⟩

end Periodic
