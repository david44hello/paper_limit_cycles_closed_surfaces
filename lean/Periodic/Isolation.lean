-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Trap
public import Periodic.ReturnOrbit
public import Periodic.Traversal
@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Periodic

open PolygonFlow
namespace Isolation

theorem passage_start {V : Field} {p q : Plane} {U S : Set Plane}
    (h : Passage V p q U S) : p ∈ S := by
  obtain ⟨T,γ,ht,rfl,_,_,_,rfl⟩ := h
  exact ⟨0,left_mem_Icc.mpr ht.le,rfl⟩

theorem compact_trace {q : ℝ → Plane} {K : Set ℝ} {A : Set Plane}
    (hK : IsCompact K) (hc : ContinuousOn q K) (hA : IsClosed A) :
    IsCompact (K ∩ q ⁻¹' A) :=
  by
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    have hc' := (hA.preimage (continuousOn_iff_continuous_domRestrict.mp hc)).isCompact
    have he : Subtype.val '' ((K.domRestrict q) ⁻¹' A) = K ∩ q ⁻¹' A := by
      ext y
      constructor
      · rintro ⟨⟨z,hz⟩,h,rfl⟩
        exact ⟨hz,h⟩
      · rintro ⟨h,h'⟩
        exact ⟨⟨y,h⟩,h',rfl⟩
    rw [← he]
    exact hc'.image continuous_subtypeVal

theorem fixed_in_trace {x : ℝ} {R : ℝ → ℝ} {K : Set ℝ}
    (hK : IsCompact K) (hn : K.Nonempty) (hmap : MapsTo R K K)
    (hchange : (∀ y ∈ K, y ≠ x → |R y-x| < |y-x|) ∨
      (∀ y ∈ K, y ≠ x → |y-x| < |R y-x|)) : x ∈ K := by
  have hc : ContinuousOn (fun y => |y-x|) K := by fun_prop
  rcases hchange with h|h
  · obtain ⟨y,hy,he⟩ := hK.exists_isMinOn hn hc
    exact (show y = x from Classical.byContradiction fun hne =>
      (h y hy hne).not_ge (he (hmap hy))) ▸ hy
  · obtain ⟨y,hy,he⟩ := hK.exists_isMaxOn hn hc
    exact (show y = x from Classical.byContradiction fun hne =>
      (h y hy hne).not_ge (he (hmap hy))) ▸ hy

/-- A compact set of intersections with the section is invariant in the
forward direction. The extremal distances then exclude other cycles. -/
theorem isolation (hit : SectionHit) : SimpleSection := by
  intro V q J x R m S hV hJ hx hq ht hf hd hm hne hnear hpass
  have hxS := passage_start hpass
  have hOrb := passage_closed_orbit hpass (show q x ∈ q '' J from ⟨x,hx,rfl⟩)
  obtain ⟨K,L,hK,hKx,hs,hc,hLo,hLx,hR,hchange⟩ :=
    section_window hJ hx ht hf hd hm hne hnear
  obtain ⟨W,hW,hsW,hW'⟩ := nearby_hits hit hV ht hOrb hxS K hKx
  have havoid : IsClosed (q '' (K \ L)) :=
    ((hK.inter_right hLo.isClosed_compl).image_of_continuousOn (hc.mono inter_subset_left)).isClosed
  refine ⟨hOrb, W ∩ (q '' (K \ L))ᶜ, hW.inter havoid.isOpen_compl,?_,?_⟩
  · intro p hp
    refine ⟨hsW hp,?_⟩
    rintro ⟨y,⟨hy,hyl⟩,rfl⟩
    have he := hpass.section hp (show q y ∈ q '' J from ⟨y,hs hy,rfl⟩)
    exact hyl ((hq (hs hy) hx he).symm ▸ hLx)
  intro A hA hsub
  let B := K ∩ q ⁻¹' A
  have hb : IsCompact B := compact_trace hK hc (orbit_compact hA).isClosed
  obtain ⟨y,hy,hya⟩ := hW' A hA (fun _ h => (hsub h).1)
  have hn : B.Nonempty := ⟨y,hy,hya⟩
  have hBL : B ⊆ L := by
    intro z hz
    by_contra h
    exact (hsub (show q z ∈ A from hz.2)).2 ⟨z,⟨hz.1,h⟩,rfl⟩
  have hmap : MapsTo R B B := by
    intro z hz
    obtain ⟨hr,_,hp⟩ := hR z (hBL hz)
    exact ⟨hr,passage_mem hV hA hz.2 hp⟩
  have hmem : x ∈ B := fixed_in_trace hb hn hmap
    (hchange.imp (fun h z hz => h z (hBL hz)) (fun h z hz => h z (hBL hz)))
  exact orbit_unique hV hA hOrb hmem.2 hxS
end Isolation

end Periodic
