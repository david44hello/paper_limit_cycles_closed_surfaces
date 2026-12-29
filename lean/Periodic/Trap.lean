-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.LocalCycle
@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Periodic

open PolygonFlow
namespace Isolation

theorem orbit_compact {V : Field} {S : Set Plane} (hs : Orbit V S) : IsCompact S := by
  obtain ⟨p,T,γ,hγ,_,hper,rfl⟩ := hs
  rw [← hper.2.1.image_Icc hper.1 0]
  exact isCompact_Icc.image (continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt)

theorem nearby_hits (hit : SectionHit) {V : Field} {q : ℝ → Plane} {x : ℝ}
    {S : Set Plane} (hV : ContDiff ℝ 1 V) (ht : Transverse V q x)
    (hs : Orbit V S) (hx : q x ∈ S) (K : Set ℝ) (hK : K ∈ 𝓝 x) :
    ∃ W, IsOpen W ∧ S ⊆ W ∧ ∀ A, Orbit V A → A ⊆ W → ∃ y ∈ K, q y ∈ A := by
  let B := {p : Plane | ∀ η, IsPath V η → η 0 = p → ∃ t, η t ∈ q '' K}
  refine ⟨interior B, isOpen_interior, ?_, ?_⟩
  · obtain ⟨p,T,γ,hγ,_,_,rfl⟩ := hs
    obtain ⟨s,hs⟩ := hx
    rintro _ ⟨a,rfl⟩
    let u := fun t => γ (t+a)
    have hu : IsPath V u := by
      intro t
      simpa [u,Function.comp_def] using (hγ (t+a)).scomp t ((hasDerivAt_id' t).add_const a)
    have he : ∃ t, u t = q x := ⟨s-a,by simpa [u] using hs⟩
    rw [mem_interior_iff_mem_nhds]
    have hev : B ∈ 𝓝 (u 0) := hit V q x u hV ht hu he K hK
    simpa only [u,zero_add] using hev
  · rintro _ ⟨_,_,γ,hγ,_,_,rfl⟩ hsub
    have hmem : γ 0 ∈ B := interior_subset (hsub (mem_range_self _))
    obtain ⟨t,y,hy,he⟩ := hmem γ hγ rfl
    exact ⟨y,hy,t,he.symm⟩

/-- A positive non-unit derivative strictly shrinks or strictly increases
the distance to the fixed point on a whole punctured neighborhood. -/
theorem strict_change {R : ℝ → ℝ} {x m : ℝ} (hx : R x = x)
    (hd : HasDerivAt R m x) (hm : 0 < m) (hne : m ≠ 1) :
    (∀ᶠ y in 𝓝 x, y ≠ x → |R y - x| < |y-x|) ∨
    (∀ᶠ y in 𝓝 x, y ≠ x → |y-x| < |R y - x|) := by
  have hs : Tendsto (fun y => |R y - x| / |y-x|) (𝓝[≠] x) (𝓝 m) := by
    simpa [slope_def_field,abs_div,hx,abs_of_pos hm] using hd.tendsto_slope.abs
  rcases lt_or_gt_of_ne hne with h|h
  · left
    refine eventually_nhdsWithin_iff.mp
      (show ∀ᶠ y in 𝓝[≠] x, |R y - x| < |y-x| from ?_)
    filter_upwards [hs.eventually (gt_mem_nhds h),self_mem_nhdsWithin] with y hy hxy
    exact (div_lt_one (abs_pos.mpr (sub_ne_zero.mpr hxy))).mp hy
  · right
    refine eventually_nhdsWithin_iff.mp
      (show ∀ᶠ y in 𝓝[≠] x, |y-x| < |R y - x| from ?_)
    filter_upwards [hs.eventually (lt_mem_nhds h),self_mem_nhdsWithin] with y hy hxy
    exact (one_lt_div (abs_pos.mpr (sub_ne_zero.mpr hxy))).mp hy

theorem section_window {V : Field} {q : ℝ → Plane} {x m : ℝ} {J : Set ℝ} {R : ℝ → ℝ}
    (hJ : IsOpen J) (hx : x ∈ J) (ht : Transverse V q x)
    (hf : R x = x) (hd : HasDerivAt R m x) (hm : 0 < m) (hne : m ≠ 1)
    (hnear : ∀ᶠ y in 𝓝 x, ∃ A, Passage V (q y) (q (R y)) (q '' J) A) :
    ∃ K L : Set ℝ, IsCompact K ∧ K ∈ 𝓝 x ∧ K ⊆ J ∧ ContinuousOn q K ∧ IsOpen L ∧ x ∈ L ∧
      (∀ y ∈ L, R y ∈ K ∧ ∃ A, Passage V (q y) (q (R y)) (q '' J) A) ∧
      ((∀ y ∈ L, y ≠ x → |R y-x| < |y-x|) ∨ (∀ y ∈ L, y ≠ x → |y-x| < |R y-x|)) := by
  have hc : ∀ᶠ y in 𝓝 x, ContinuousAt q y :=
    (ht.1.eventually (by simp)).mono fun _ h => h.continuousAt
  obtain ⟨B,hB,hBo,hBx⟩ := mem_nhds_iff.mp (inter_mem (hJ.mem_nhds hx) hc)
  obtain ⟨K,hK,hKx,hKsub⟩ := exists_compact_subset hBo hBx
  have hk := mem_interior_iff_mem_nhds.mp hKx
  have hR : ∀ᶠ y in 𝓝 x, R y ∈ K := hd.continuousAt.tendsto (by rwa [hf])
  have hsub : K ⊆ J := fun _ h => (hB (hKsub h)).1
  have hcont : ContinuousOn q K := fun _ h => (hB (hKsub h)).2.continuousWithinAt
  rcases strict_change hf hd hm hne with hs|hs
  · obtain ⟨L,hL,hLo,hLx⟩ := mem_nhds_iff.mp ((hR.and hnear).and hs)
    exact ⟨K,L,hK,hk,hsub,hcont,hLo,hLx,fun _ h => (hL h).1,Or.inl (fun _ h => (hL h).2)⟩
  · obtain ⟨L,hL,hLo,hLx⟩ := mem_nhds_iff.mp ((hR.and hnear).and hs)
    exact ⟨K,L,hK,hk,hsub,hcont,hLo,hLx,fun _ h => (hL h).1,Or.inr (fun _ h => (hL h).2)⟩

end Isolation

end Periodic
