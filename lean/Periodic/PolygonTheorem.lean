-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Traversal
public import Periodic.PositiveMultiplier
public import Periodic.PersistenceMap
public import Periodic.Incident
public import Periodic.LiftLimit
public import Periodic.OvalLimit
public import Periodic.Passage
public import Periodic.Joint
public import Periodic.Concatenate
@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Periodic

namespace PolygonFlow
open Periodic.Polygon PolygonData SectionRay Rays

variable {k p b c N : ℕ} {P B C : System k} {δ ε : ℝ}

/-- The two small parameters are chosen in order. The selected simple
returns first survive rounding the corners and then the change of level. -/
theorem lifted_returns (dep : ReturnDependence) (hk : 3 ≤ k) (F : Frame k)
    (hp : ∀ i, Deg k p (P i)) (hb : ∀ i, Deg k b (B i)) (hc : ∀ i, Deg k c (C i))
    (hchoice : C = B ∨ C = 1 ∧ ∀ i, ∀ t ∈ Icc (0:ℝ) 1, ∀ x, 0 < B i t x)
    (hN : Many (PiecewiseShift.SimpleClosed P B) N) :
    ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧
      Many (SimpleReturn (lifted F P B C δ ε) (onLift F P B C δ ε)) N := by
  obtain ⟨x,hx,hi⟩ := hN
  have hbase : Many (SimpleReturn (plain P B) (incident F B C)) N :=
    ⟨x,hx,fun i => simple_incident hk F hb hchoice (hi i)⟩
  obtain ⟨δ,hround,hδ⟩ :=
    ((persist dep (approaches_oval hk F hp hb hc) hbase).and eventually_mem_nhdsWithin).exists
  obtain ⟨ε,hlift,hε⟩ :=
    ((persist dep (approaches_lift F hp hb hc δ) hround).and eventually_mem_nhdsWithin).exists
  exact ⟨δ,ε,hδ,hε,hlift⟩

theorem many_cycles (iso : SimpleSection) (hk : 3 ≤ k) (F : Frame k)
    (hp : ∀ i, Deg k p (P i)) (hb : ∀ i, Deg k b (B i)) (hc : ∀ i, Deg k c (C i))
    (hε : 0 < ε)
    (hN : Many (SimpleReturn (lifted F P B C δ ε) (onLift F P B C δ ε)) N) :
    Many (LimitCycle (vectorField F.L F.s P B C δ ε true)) N := by
  let q := sectionMap F hk δ ε
  let J := sectionDomain k δ ε
  let V := vectorField F.L F.s P B C δ ε true
  have hJ : IsOpen J := isOpen_Ioo.preimage (show Continuous (fun x => δ+ε*x) by fun_prop)
  have hq : InjOn q J := sectionMap_injOn F hk δ hε.ne'
  have hV : ContDiff ℝ 1 V := (fieldDeg_vectorField F.L F.s δ ε true hp hb hc).smooth
  have one {x y} (h : Connects (lifted F P B C δ ε) (onLift F P B C δ ε) x y) :
      x ∈ J ∧ Transverse V q x ∧ ∃ S, Passage V (q x) (q y) (q '' J) S := by
    obtain ⟨hx,_,ht,γ,hγ⟩ := lift_traversal hk F hp hb hc hε h
    exact ⟨hx,ht,_,Traversal.passage (by omega : 0 < k) hγ⟩
  obtain ⟨x,hx,hs⟩ := hN
  have select (i : Fin N) :
      ∃ S, LimitCycle V S ∧ x i ∈ J ∧ Passage V (q (x i)) (q (x i)) (q '' J) S := by
    obtain ⟨R,hR,hnear,m,hd,hne⟩ := hs i
    have hi := hnear.self_of_nhds
    rw [hR] at hi
    obtain ⟨hx',ht,S,hS⟩ := one hi
    have hone := hnear.mono fun y hy => (one hy).2.2
    have hm := positive_multiplier (lifted_regular F hp hb hc δ ε) hnear hd Stability.first_variation
    exact ⟨S,iso V q J _ R m S hV hJ hx' hq ht hR hd hm hne hone hS,hx',hS⟩
  choose S hcy hJx hpass using select
  refine ⟨S,?_,hcy⟩
  intro i j hij
  have hit : q (x i) ∈ S j := by
    rw [← hij]
    obtain ⟨T,γ,ht,h0,_,_,_,he⟩ := hpass i
    rw [← he]
    exact ⟨0,left_mem_Icc.mpr ht.le,h0⟩
  exact hx (hq (hJx i) (hJx j) ((hpass j).section hit ⟨x i,hJx i,rfl⟩))

theorem finite_selection (flow : PiecewiseShift.AnalyticLegIVP) (dep : ReturnDependence)
    (iso : SimpleSection) (hk : 3 ≤ k)
    (hp : ∀ i, Deg k p (P i)) (hb : ∀ i, Deg k b (B i)) (hc : ∀ i, Deg k c (C i))
    (hchoice : C = B ∨ C = 1 ∧ ∀ i, ∀ t ∈ Icc (0:ℝ) 1, ∀ x, 0 < B i t x)
    (hN : Many (Isolated (PiecewiseClosed P B)) N) :
    (N : ℕ∞) ≤ PlanarNumber (k-1+c+max p (k-1+b)) := by
  obtain ⟨a,hs⟩ := PiecewiseShift.shift_simple_closed flow hk hp hb hN
  let F := parabolaFrame hk
  have hp' := deg_perturbLast a hp hb
  obtain ⟨δ,ε,_,hε,hret⟩ := lifted_returns dep hk F hp' hb hc hchoice hs
  have hm := many_cycles iso hk F hp' hb hc hε hret
  have he := fieldDeg_vectorField F.L F.s δ ε true hp' hb hc
  rw [show max (max p b) (k-1+b) = max p (k-1+b) by omega] at he
  exact hm.le_count.trans (planar_le he)

end PolygonFlow

/-- The two comparisons, without any planar finiteness input. -/
theorem polygon_theorem (flow : PiecewiseShift.AnalyticLegIVP)
    (variation : Stability.FirstVariation) (iso : SimpleSection) :
    PolygonComparison := by
  have dep : PolygonFlow.ReturnDependence := PolygonFlow.concatenate (PolygonFlow.one_leg variation)
  intro k p b hk P B hp hb
  constructor
  · exact count_le fun _ h => PolygonFlow.finite_selection flow dep iso hk hp hb hb (Or.inl rfl) h
  intro hpos
  exact count_le fun _ h => PolygonFlow.finite_selection flow dep iso hk hp hb
    (C := 1) (c := 0) (fun _ => Deg.const 1) (Or.inr ⟨rfl,hpos⟩) h

end Periodic
