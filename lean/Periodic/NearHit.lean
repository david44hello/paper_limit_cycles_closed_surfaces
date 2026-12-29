-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
public import Periodic.LocalCycle
@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Periodic

/-- Uniform continuous dependence along a full solution on each compact time interval. -/
def FollowsPaths : Prop :=
  ∀ (V : Field) (γ : ℝ → Plane), ContDiff ℝ 1 V → IsPath V γ →
    ∀ a b ε : ℝ, 0 < ε → ∀ᶠ p in 𝓝 (γ 0), ∀ η, IsPath V η → η 0 = p →
      ∀ t ∈ Icc a b, ‖η t - γ t‖ < ε

/-- The tangent and the field vector form the columns of the derivative of the chart. -/
private theorem transverse_chart_deriv {V : Field} {q : ℝ → Plane} {x : ℝ}
    (hq : Transverse V q x) :
    ∃ e : Plane ≃L[ℝ] Plane,
      HasStrictFDerivAt (fun z : Plane => q z.1 + z.2 • V (q x))
        (e : Plane →L[ℝ] Plane) (x, 0) ∧ e (0, 1) = V (q x) := by
  let a := deriv q x
  let b := V (q x)
  let L := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight a +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight b
  have hdet : a.1 * b.2 - a.2 * b.1 ≠ 0 := hq.2
  have hinj : Function.Injective L := by
    intro z w h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    change z.1 * a.1 + z.2 * b.1 = w.1 * a.1 + w.2 * b.1 at h₁
    change z.1 * a.2 + z.2 * b.2 = w.1 * a.2 + w.2 * b.2 at h₂
    apply Prod.ext
    · apply mul_right_cancel₀ hdet
      linear_combination b.2 * h₁ - b.1 * h₂
    · apply mul_right_cancel₀ hdet
      linear_combination a.1 * h₂ - a.2 * h₁
  refine ⟨(LinearEquiv.ofInjectiveEndo L.toLinearMap hinj).toContinuousLinearEquiv, ?_, ?_⟩
  · have dq := (hq.1.hasStrictDerivAt_deriv (by norm_num)).hasStrictFDerivAt
    change HasStrictFDerivAt _ L (x, 0)
    exact (dq.comp (x, (0 : ℝ)) hasStrictFDerivAt_fst).add
      ((hasStrictFDerivAt_snd (𝕜 := ℝ) (p := (x, (0 : ℝ)))).smul_const b)
  · change (0 : ℝ) • a + (1 : ℝ) • b = b
    simp

/-- The second inverse coordinate vanishes on the section and has unit velocity
along the reference path at the crossing. Shrinking the chart keeps the first
coordinate in the prescribed parameter neighborhood. -/
private theorem transverse_height {V : Field} {q : ℝ → Plane} {x τ : ℝ}
    {γ : ℝ → Plane} (hq : Transverse V q x) (hγ : IsPath V γ) (hτ : γ τ = q x)
    {J : Set ℝ} (hJ : J ∈ 𝓝 x) :
    ∃ s : Plane → ℝ, s (γ τ) = 0 ∧ HasDerivAt (s ∘ γ) 1 τ ∧
      ∀ᶠ z in 𝓝 (γ τ), ContinuousAt s z ∧ (s z = 0 → z ∈ q '' J) := by
  let F : Plane → Plane := fun z => q z.1 + z.2 • V (q x)
  obtain ⟨e, he, hv⟩ := transverse_chart_deriv hq
  have dF : HasStrictFDerivAt F (e : Plane →L[ℝ] Plane) (x, 0) := he
  let G := dF.localInverse F e (x, 0)
  have hbase : F (x, 0) = γ τ := by simp [F, hτ]
  refine ⟨fun z => (G z).2, ?_, ?_, ?_⟩
  · rw [← hbase]
    exact congrArg Prod.snd dF.localInverse_apply_image
  · have hvel : e.symm (V (γ τ)) = (0, 1) := by
      rw [hτ, ← hv, e.symm_apply_apply]
    have ds := dF.to_localInverse.snd.hasFDerivAt.comp_hasDerivAt_of_eq τ (hγ τ) hbase
    change HasDerivAt _ (e.symm (V (γ τ))).2 τ at ds
    rw [hvel] at ds
    exact ds
  · rw [← hbase]
    have hparam : ∀ᶠ z in 𝓝 (F (x, 0)), (G z).1 ∈ J :=
      dF.localInverse_tendsto.fst_nhds hJ
    have htgt := (dF.toOpenPartialHomeomorph F).open_target.mem_nhds
      dF.image_mem_toOpenPartialHomeomorph_target
    filter_upwards [htgt, hparam, dF.eventually_right_inverse] with z hz hu hinv
    refine ⟨((dF.toOpenPartialHomeomorph F).continuousAt_symm hz).snd, fun hs => ?_⟩
    refine ⟨(G z).1, hu, ?_⟩
    change F (G z) = z at hinv
    simpa [F, hs] using hinv

/-- A positive derivative at a zero gives opposite strict signs at the ends
of an arbitrarily small closed interval about the zero. -/
private theorem crossing_interval {f : ℝ → ℝ} {τ : ℝ} (hf : f τ = 0)
    (hd : HasDerivAt f 1 τ) {P : ℝ → Prop} (hP : ∀ᶠ t in 𝓝 τ, P t) :
    ∃ a b : ℝ, a < τ ∧ τ < b ∧ f a < 0 ∧ 0 < f b ∧ ∀ t ∈ Icc a b, P t := by
  have hpos : ∀ᶠ t in 𝓝[≠] τ, 0 < slope f τ t :=
    (hasDerivAt_iff_tendsto_slope.mp hd).eventually (eventually_gt_nhds zero_lt_one)
  have hnear : ∀ᶠ t in 𝓝 τ, t ≠ τ → 0 < slope f τ t :=
    eventually_nhdsWithin_iff.mp hpos
  obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp (hP.and hnear)
  rw [Real.closedBall_eq_Icc] at h
  have ha : τ - r < τ := sub_lt_self τ hr
  have hb : τ < τ + r := lt_add_of_pos_right τ hr
  have hab := (ha.trans hb).le
  refine ⟨τ - r, τ + r, ha, hb, ?_, ?_, fun _ ht => (h ht).1⟩
  · exact ((slope_pos_iff_gt ha).mp ((h (left_mem_Icc.mpr hab)).2 ha.ne)).trans_eq hf
  · exact hf.symm.trans_lt ((slope_pos_iff hb).mp ((h (right_mem_Icc.mpr hab)).2 hb.ne'))

/-- A uniform perturbation stays in the coordinate chart and preserves the
strict endpoint signs. Its height therefore vanishes inside the given time neighborhood. -/
private theorem stable_crossing {γ : ℝ → Plane} {τ : ℝ} {s : Plane → ℝ}
    {S : Set Plane} {I : Set ℝ} (hI : I ∈ 𝓝 τ) (hγ : ContinuousAt γ τ)
    (hzero : s (γ τ) = 0) (hd : HasDerivAt (s ∘ γ) 1 τ)
    (hs : ∀ᶠ z in 𝓝 (γ τ), ContinuousAt s z ∧ (s z = 0 → z ∈ S)) :
    ∃ a b ε : ℝ, 0 < ε ∧ ∀ η : ℝ → Plane, Continuous η →
      (∀ t ∈ Icc a b, ‖η t - γ t‖ < ε) → ∃ t ∈ I, η t ∈ S := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hs
  have hnear : ∀ᶠ t in 𝓝 τ, t ∈ I ∧ dist (γ t) (γ τ) < r / 2 :=
    (eventually_mem_set.mpr hI).and (hγ.eventually (Metric.ball_mem_nhds _ (half_pos hr)))
  obtain ⟨a, b, ha, hb, hneg, hpos, htime⟩ :=
    crossing_interval (f := s ∘ γ) hzero hd hnear
  have hab := (ha.trans hb).le
  have hc (t : ℝ) (ht : t ∈ Icc a b) : ContinuousAt s (γ t) :=
    (hball ((htime t ht).2.trans (half_lt_self hr))).1
  obtain ⟨u, hu, hleft⟩ := Metric.eventually_nhds_iff.mp
    ((hc a (left_mem_Icc.mpr hab)).eventually (eventually_lt_nhds hneg))
  obtain ⟨v, hv, hright⟩ := Metric.eventually_nhds_iff.mp
    ((hc b (right_mem_Icc.mpr hab)).eventually (eventually_gt_nhds hpos))
  refine ⟨a, b, min (r / 2) (min u v), lt_min (half_pos hr) (lt_min hu hv), ?_⟩
  intro η hη hclose
  have hdist (t : ℝ) (ht : t ∈ Icc a b) :
      dist (η t) (γ t) < r / 2 ∧ dist (η t) (γ t) < u ∧ dist (η t) (γ t) < v := by
    simpa only [dist_eq_norm, lt_min_iff] using hclose t ht
  have hchart (t : ℝ) (ht : t ∈ Icc a b) :
      ContinuousAt s (η t) ∧ (s (η t) = 0 → η t ∈ S) := by
    apply hball
    calc
      dist (η t) (γ τ) ≤ dist (η t) (γ t) + dist (γ t) (γ τ) := dist_triangle _ _ _
      _ < r / 2 + r / 2 := add_lt_add (hdist t ht).1 (htime t ht).2
      _ = r := add_halves _
  have hcont : ContinuousOn (s ∘ η) (Icc a b) :=
    fun t ht => ((hchart t ht).1.comp hη.continuousAt).continuousWithinAt
  have hsign : 0 ∈ Icc ((s ∘ η) a) ((s ∘ η) b) :=
    ⟨(hleft (hdist a (left_mem_Icc.mpr hab)).2.1).le,
     (hright (hdist b (right_mem_Icc.mpr hab)).2.2).le⟩
  obtain ⟨t, ht, hz⟩ := intermediate_value_Icc hab hcont hsign
  exact ⟨t, (htime t ht).1, (hchart t ht).2 hz⟩

/-- Nearby full solutions meet the given transverse arc. -/
theorem section_hit (flows : FollowsPaths) : SectionHit := by
  intro V q x γ hV hq hγ hhit J hJ
  obtain ⟨τ, hτ⟩ := hhit
  obtain ⟨s, hzero, hd, hs⟩ := transverse_height hq hγ hτ hJ
  obtain ⟨a, b, ε, hε, hstable⟩ :=
    stable_crossing univ_mem (hγ τ).continuousAt hzero hd hs
  filter_upwards [flows V γ hV hγ a b ε hε] with p hp
  intro η hη hpη
  have hc : Continuous η := continuous_iff_continuousAt.mpr fun t => (hη t).continuousAt
  obtain ⟨t, _, ht⟩ := hstable η hc (hp η hη hpη)
  exact ⟨t, ht⟩

end Periodic
