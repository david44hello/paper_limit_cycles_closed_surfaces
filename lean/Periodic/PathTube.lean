-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
public import Periodic.PolygonFlow
public import Periodic.Stability
@[expose] public section
noncomputable section
open Real Set Filter Topology MeasureTheory

namespace Periodic.PolygonFlow

variable {k : ℕ} {f : System k} {U : Region k} {g : ℝ → System k} {V : ℝ → Region k}

/-- Taking the derivative in the second argument preserves joint continuity here. -/
private theorem smooth_of_joint {F : Scalar} {t x : ℝ}
    (h : ContDiffAt ℝ 2 (Function.uncurry F) (t, x)) : Stability.Smooth F t x := by
  refine ⟨h.continuousAt, ?_, ?_⟩
  · have hd : ContDiffAt ℝ 1 (fun z : Plane => fderiv ℝ (F z.1) z.2) (t, x) := by
      apply ContDiffAt.fderiv (f := fun z : Plane => F z.1) (g := Prod.snd) (n := 2)
      · exact h.comp ((t, x), x) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
      · exact contDiffAt_snd
      · exact le_rfl
    exact hd.continuousAt.clm_apply (continuousAt_const (y := (1 : ℝ)))
  · exact h.comp x (contDiffAt_const.prodMk contDiffAt_id)

/-- A single closed tube works for all sufficiently small parameters. The extra
coordinate tending to infinity lets compactness choose a common bound at the
same time as the parameter neighborhood. -/
private theorem uniform_path_bounds (happ : Approaches f U g V) (i : Fin k)
    {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 1))
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, U i t (u t)) :
    ∃ r M : ℝ, 0 < r ∧ 0 < M ∧
      ∀ᶠ p in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, |x - u t| ≤ r →
        V p i t x ∧ Stability.Controlled (g p i) t x M ∧ |g p i t x| ≤ M := by
  let graph := (fun t => (t, u t)) '' Icc (0 : ℝ) 1
  have hc : IsCompact graph := isCompact_Icc.image_of_continuousOn
    (continuousOn_id.prodMk hu)
  let good (q : ℝ × ℝ) (z : Plane) := z.1 ∈ Icc (0 : ℝ) 1 →
    V q.2 i z.1 z.2 ∧ Stability.Controlled (g q.2 i) z.1 z.2 q.1 ∧ |g q.2 i z.1 z.2| ≤ q.1
  have hall : ∀ᶠ w in ((atTop : Filter ℝ) ×ˢ 𝓝[>] (0 : ℝ)) ×ˢ 𝓝ˢ graph, good w.1 w.2 := by
    apply hc.mem_prod_nhdsSet_of_forall
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨C, _, hC⟩ := happ.2.1 i t ht _ (hv t ht)
    obtain ⟨P, hp, Z, hz, h⟩ := eventually_prod_iff.mp hC
    refine (((eventually_ge_atTop C).prod_mk hp).prod_mk
      (eventually_nhdsWithin_iff.mp hz)).mono ?_
    rintro ⟨⟨M, p⟩, s, x⟩ ⟨⟨hM, hP⟩, hZ⟩ hs
    obtain ⟨hV, hd, hval, hdx, hdxx⟩ := h hP (hZ ⟨hs, mem_univ _⟩)
    exact ⟨hV, ⟨smooth_of_joint hd, hdx.trans hM, hdxx.trans hM⟩, hval.trans hM⟩
  obtain ⟨Q, hQ, Z, hZ, hgood⟩ := eventually_prod_iff.mp hall
  obtain ⟨M, hp, hM⟩ := (hQ.curry.and (eventually_gt_atTop 0)).exists
  obtain ⟨r, hr, hsub⟩ := (Metric.hasBasis_nhdsSet_cthickening hc).eventually_iff.mp hZ
  refine ⟨r, M, hr, hM, ?_⟩
  filter_upwards [hp] with p hP
  intro t ht x hx
  apply hgood hP (hsub (x := (t, x)) ?_) ht
  apply Metric.mem_cthickening_of_dist_le (t, x) (t, u t) r graph ⟨t, ht, rfl⟩
  simpa only [Prod.dist_eq, dist_self, Real.dist_eq, max_le_iff] using And.intro hr.le hx

/-- On a fixed path, a uniform bound and convergence away from the joins
give vanishing integral error, both for fields and for spatial derivatives. -/
private theorem errorSize_tendsto {F : Scalar} {G : ℝ → Scalar} {M : ℝ} {u : ℝ → ℝ}
    (hu : ContinuousOn u (Icc 0 1))
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ContinuousAt (Function.uncurry F) (t, u t))
    (hg : ∀ᶠ p in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
      ContinuousAt (Function.uncurry (G p)) (t, u t) ∧ |G p t (u t)| ≤ M)
    (hlim : ∀ t ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun q : Plane => G q.1 t q.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 (u t)) (𝓝 (F t (u t)))) :
    Tendsto (fun p => Stability.errorSize (G p) F 0 1 u) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hc : ContinuousOn (fun t => (t, u t)) (Icc 0 1) := continuousOn_id.prodMk hu
  have hF : ContinuousOn (fun t => F t (u t)) (Icc 0 1) := fun t ht =>
    (hf t ht).comp_continuousWithinAt (f := fun s => (s, u s)) (hc t ht)
  let err (p t : ℝ) := |G p t (u t) - F t (u t)|
  suffices Tendsto (fun p => ∫ t in (0 : ℝ)..1, err p t) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ _ in (0 : ℝ)..1, (0 : ℝ))) by
    rwa [intervalIntegral.integral_zero] at this
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (F := err) (f := fun _ => (0 : ℝ)) (fun t => M + |F t (u t)|) ?_ ?_ ?_ ?_
  · filter_upwards [hg] with p hp
    have hG : ContinuousOn (fun t => G p t (u t)) (Icc 0 1) := fun t ht =>
      (hp t ht).1.comp_continuousWithinAt (f := fun s => (s, u s)) (hc t ht)
    rw [uIoc_of_le zero_le_one]
    exact ((hG.sub hF).abs.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [hg] with p hp
    refine Eventually.of_forall fun t ht => ?_
    rw [uIoc_of_le zero_le_one] at ht
    have hb := (hp t (Ioc_subset_Icc_self ht)).2
    simpa only [err, Real.norm_eq_abs, abs_abs] using
      (norm_sub_le (G p t (u t)) (F t (u t))).trans
        (add_le_add_left (by simpa only [Real.norm_eq_abs] using hb) _)
  · exact (continuousOn_const.add hF.abs).intervalIntegrable_of_Icc zero_le_one
  · filter_upwards [Measure.ae_ne volume (1 : ℝ)] with t hne
    intro ht
    rw [uIoc_of_le zero_le_one] at ht
    have hpoint : Tendsto (fun p => G p t (u t)) (𝓝[>] (0 : ℝ)) (𝓝 (F t (u t))) :=
      (hlim t ⟨ht.1, lt_of_le_of_ne ht.2 hne⟩).comp (tendsto_id.prodMk tendsto_const_nhds)
    simpa only [err, sub_self, abs_zero] using
      (hpoint.sub (tendsto_const_nhds (x := F t (u t)))).abs

/-- Each regular solution on one side has a common tube for the approaching
fields, with both integral errors tending to zero on the original solution. -/
theorem path_tube (happ : Approaches f U g V) (i : Fin k) {u : ℝ → ℝ}
    (hu : Solves (f i) 0 1 u) (hv : ∀ t ∈ Icc (0 : ℝ) 1, U i t (u t)) :
    Stability.Ready (f i) 0 1 u ∧
    ∃ r M : ℝ, 0 < r ∧ 0 < M ∧
      (∀ᶠ p in 𝓝[>] (0 : ℝ), Stability.Tube (g p i) 0 1 u (fun _ => M) r M ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, |x - u t| ≤ r → V p i t x)) ∧
      Tendsto (fun p => Stability.errorSize (g p i) (f i) 0 1 u) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      Tendsto (fun p => Stability.errorSize (Stability.dx (g p i)) (Stability.dx (f i)) 0 1 u)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hc : ContinuousOn u (Icc 0 1) := fun t ht =>
    (hu t ht).continuousAt.continuousWithinAt
  have hready : Stability.Ready (f i) 0 1 u := by
    refine ⟨hu, fun t ht => ?_⟩
    filter_upwards [self_mem_nhdsWithin, (happ.1 i t ht _ (hv t ht)).2] with z hz hU
    exact smooth_of_joint (happ.1 i _ hz.1 _ hU).1
  have hs (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : Stability.Smooth (f i) t (u t) :=
    (hready.2 t ht).self_of_nhdsWithin ⟨ht, mem_univ _⟩
  obtain ⟨r, M, hr, hM, hbounds⟩ := uniform_path_bounds happ i hc hv
  have hcenter : ∀ᶠ p in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
      Stability.Controlled (g p i) t (u t) M ∧ |g p i t (u t)| ≤ M := by
    filter_upwards [hbounds] with p hp
    exact fun t ht => (hp t ht (u t) (by simpa using hr.le)).2
  have hlim (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :=
    happ.2.2 i t ht _ (hv t (Ioo_subset_Icc_self ht))
  refine ⟨hready, r, M, hr, hM, ?_, ?_, ?_⟩
  · filter_upwards [hbounds] with p hp
    refine ⟨⟨zero_lt_one, hr, hc, continuousOn_const, fun _ _ => hM.le, ?_, ?_⟩,
      fun t ht x hx => (hp t ht x hx).1⟩
    · simp [intervalIntegral.integral_const]
    · exact fun t ht x hx => (hp t ht x hx).2.1
  · refine errorSize_tendsto (G := fun p => g p i) (M := M) hc
      (fun t ht => (hs t ht).1) ?_ (fun t ht => (hlim t ht).1)
    filter_upwards [hcenter] with p hp
    exact fun t ht => ⟨(hp t ht).1.1.1, (hp t ht).2⟩
  · refine errorSize_tendsto (G := fun p => Stability.dx (g p i)) (M := M) hc
      (fun t ht => (hs t ht).2.1) ?_ (fun t ht => (hlim t ht).2)
    filter_upwards [hcenter] with p hp
    exact fun t ht => ⟨(hp t ht).1.1.2.1, (hp t ht).1.2.1⟩

end Periodic.PolygonFlow
