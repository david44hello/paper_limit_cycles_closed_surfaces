-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
public import Periodic.Stability
@[expose] public section
noncomputable section
open Real Set Filter Topology Metric
open scoped NNReal
namespace Periodic.Stability

variable {f : Scalar} {a b : ℝ} {u : ℝ → ℝ}

/-- The relative neighborhood of smoothness contains the graph point itself. -/
theorem ready_smooth (hu : Ready f a b u) {t : ℝ} (ht : t ∈ Icc a b) :
    Smooth f t (u t) :=
  (hu.2 t ht).self_of_nhdsWithin ⟨ht, mem_univ _⟩

/-- A solution strictly inside a controlled tube has a relative neighborhood of
smoothness at each point of its graph, including both endpoints. -/
theorem tube_ready {g K y : ℝ → ℝ} {r M : ℝ} (ht : Tube f a b g K r M)
    (hy : Solves f a b y) (hclose : ∀ t ∈ Icc a b, |y t - g t| < r) :
    Ready f a b y := by
  refine ⟨hy, fun t htime => ?_⟩
  have hg : ContinuousOn (fun p : Plane => g p.1) (Icc a b ×ˢ univ) :=
    ht.cont.comp continuousOn_fst (fun _ hp => hp.1)
  have hd : ContinuousOn (fun p : Plane => |p.2 - g p.1|) (Icc a b ×ˢ univ) :=
    (continuousOn_snd.sub hg).abs
  have hnear : ∀ᶠ p : Plane in 𝓝[Icc a b ×ˢ univ] (t, y t), |p.2 - g p.1| < r :=
    (hd (t, y t) ⟨htime, mem_univ _⟩).eventually (gt_mem_nhds (hclose t htime))
  filter_upwards [self_mem_nhdsWithin, hnear] with p hp hdist
  exact (ht.bound p.1 hp.1 p.2 hdist.le).1

/-- Joint continuity of the spatial derivative gives a common Lipschitz
constant on a state ball for all nearby times in the interval. -/
private theorem local_lipschitz (hu : Ready f a b u) {t : ℝ} (ht : t ∈ Icc a b) :
    ∃ K : ℝ≥0, ∃ ε > 0, ∀ s ∈ Icc a b, s ∈ ball t ε →
      LipschitzOnWith K (f s) (ball (u t) ε) := by
  obtain ⟨K, hK⟩ := exists_gt ‖dx f t (u t)‖₊
  have hbound : ∀ᶠ p : Plane in 𝓝 (t, u t), ‖dx f p.1 p.2‖₊ < K :=
    (ready_smooth hu ht).2.1.nnNorm.eventually (gt_mem_nhds hK)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hu.2 t ht).and (hbound.filter_mono nhdsWithin_le_nhds))
  rw [← ball_prod_same] at hball
  refine ⟨K, ε, hε, fun s hs hst => ?_⟩
  have hsmooth (x : ℝ) (hx : x ∈ ball (u t) ε) :
      Smooth f s x ∧ ‖dx f s x‖₊ < K :=
    hball (a := (s, x)) ⟨⟨hst, hx⟩, hs, mem_univ _⟩
  exact (convex_ball (u t) ε).lipschitzOnWith_of_nnNorm_deriv_le
    (fun x hx => (hsmooth x hx).1.2.2.differentiableAt (by norm_num))
    (fun x hx => (hsmooth x hx).2.le)

/-- Local forward uniqueness extends a meeting to a strictly later time
whenever there is time left in the interval. -/
private theorem later_meeting {v : ℝ → ℝ} {t : ℝ}
    (hu : Ready f a b u) (hv : Solves f a b v) (ht : t ∈ Icc a b)
    (htb : t < b) (heq : u t = v t) :
    ∃ c ∈ Ioc t b, u c = v c := by
  obtain ⟨K, ε, hε, hlip⟩ := local_lipschitz hu ht
  have hu' : {s | u s ∈ ball (u t) ε} ∈ 𝓝 t :=
    (hu.1 t ht).continuousAt.preimage_mem_nhds (ball_mem_nhds _ hε)
  have hv' : {s | v s ∈ ball (u t) ε} ∈ 𝓝 t :=
    (hv t ht).continuousAt.preimage_mem_nhds (by rw [heq]; exact ball_mem_nhds _ hε)
  obtain ⟨c, hc, hstay⟩ := exists_Ico_subset_of_mem_nhds'
    (inter_mem (ball_mem_nhds t hε) (inter_mem hu' hv')) htb
  have hsub : Icc t c ⊆ Icc a b := Icc_subset_Icc ht.1 hc.2
  have htime : Ico t c ⊆ Icc a b := Ico_subset_Icc_self.trans hsub
  have hagree : EqOn u v (Icc t c) :=
    ODE_solution_unique_of_mem_Icc_right (s := fun _ => ball (u t) ε)
      (fun s hs => hlip s (htime hs) (hstay hs).1)
      (fun s hs => (hu.1 s (hsub hs)).continuousAt.continuousWithinAt)
      (fun s hs => (hu.1 s (htime hs)).hasDerivWithinAt)
      (fun _ hs => (hstay hs).2.1)
      (fun s hs => (hv s (hsub hs)).continuousAt.continuousWithinAt)
      (fun s hs => (hv s (htime hs)).hasDerivWithinAt)
      (fun _ hs => (hstay hs).2.2) heq
  exact ⟨c, hc, hagree (right_mem_Icc.mpr hc.1.le)⟩

/-- The terminal map takes the initial value of a regular solution to its endpoint. -/
theorem ready_unique (hab : a < b) (hu : Ready f a b u) :
    terminalMap f a b (u a) = u b := by
  have hex : ∃ z, ∃ v, Ready f a b v ∧ v a = u a ∧ v b = z :=
    ⟨u b, u, hu, rfl, rfl⟩
  obtain ⟨v, hv, ha, hb⟩ := Classical.epsilon_spec hex
  -- The two solutions meet at the initial time, so compactness gives a last meeting.
  have hcu : ContinuousOn u (Icc a b) := fun t ht =>
    (hu.1 t ht).continuousAt.continuousWithinAt
  have hcv : ContinuousOn v (Icc a b) := fun t ht =>
    (hv.1 t ht).continuousAt.continuousWithinAt
  have hcompact : IsCompact {t ∈ Icc a b | u t = v t} :=
    isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_eq hcu hcv) (fun _ ht => ht.1)
  obtain ⟨t, ⟨ht, heq⟩, hlast⟩ :=
    hcompact.exists_isGreatest ⟨a, left_mem_Icc.mpr hab.le, ha.symm⟩
  have htb : t = b := by
    by_contra hne
    obtain ⟨c, hc, hc_eq⟩ := later_meeting hu hv.1 ht (ht.2.lt_of_ne hne) heq
    exact hc.1.not_ge (hlast ⟨⟨ht.1.trans hc.1.le, hc.2⟩, hc_eq⟩)
  subst t
  exact hb.symm.trans heq.symm

end Periodic.Stability
