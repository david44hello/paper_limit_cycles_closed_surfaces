-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Transversal
public import Periodic.LiftPath
public import Periodic.Rigid
@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Periodic

namespace PolygonFlow
open Periodic.Polygon PolygonData SectionRay Rays

variable {k p b c : ℕ} {P B C : System k} {δ ε : ℝ}

def sectionDomain (k : ℕ) (δ ε : ℝ) : Set ℝ :=
  {x | δ + ε*x ∈ Ioo 0 (rayWidth k ^ k)}

theorem lift_traversal (hk : 3 ≤ k) (F : Frame k)
    (hp : ∀ i, Deg k p (P i)) (hb : ∀ i, Deg k b (B i)) (hc : ∀ i, Deg k c (C i))
    (hε : 0 < ε) {x y : ℝ}
    (h : Connects (lifted F P B C δ ε) (onLift F P B C δ ε) x y) :
    let q := sectionMap F hk δ ε
    let J := sectionDomain k δ ε
    let V := vectorField F.L F.s P B C δ ε true
    x ∈ J ∧ y ∈ J ∧ Transverse V q x ∧
      ∃ γ : Fin k → ℝ → Plane, Traversal V (q x) (q y) (q '' J) γ := by
  intro q J V
  obtain ⟨v,u,rfl,rfl,hu⟩ := h
  let γ := fun i t => Oval.z F i (δ+ε*u i t) t
  have hh (i) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      δ+ε*u i t ∈ Ioo 0 (rayWidth k ^ k) := ((hu i).2.2.1 t ht).1.1
  have hs (i) := lift_path hk F hp hb hc hε i (hu i).2.2.2 (hu i).2.2.1
  have hlast : (last hk).val + 1 = k := by simp only [last]; omega
  have h0 : u (first hk) 0 = v 0 := (hu _).1
  have h1 : u (last hk) 1 = v k := (hu _).2.1.trans (congrArg v hlast)
  have hx : v 0 ∈ J := by rw [← h0]; exact hh _ _ (left_mem_Icc.mpr zero_le_one)
  have hy : v k ∈ J := by rw [← h1]; exact hh _ _ (right_mem_Icc.mpr zero_le_one)
  have hg0 : γ (first hk) 0 = q (v 0) := by
    simp only [γ,q,Oval.z,h0,F.p_zero,sectionMap,levelPoint]
  have hg1 : γ (last hk) 1 = q (v k) := by
    simp only [γ,q,Oval.z,h1,F.p_one,F.b_next,nextIndex_last,sectionMap,levelPoint]
  refine ⟨hx,hy,?_,γ,fun i => (hs i).2,?_,?_,?_,?_⟩
  · apply transverse_sectionMap F hk P B C true hε hx
    have hneg := (hs (first hk)).1 0 (left_mem_Icc.mpr zero_le_one)
    change dot (normal F.L F.s P B C δ ε (γ (first hk) 0)) (F.p (first hk) 0) < 0 at hneg
    rwa [hg0,F.p_zero] at hneg
  · intro i hi
    rw [show i = first hk from Fin.ext hi]
    exact hg0
  · intro i hi
    rw [show i = last hk from Fin.ext (by omega)]
    exact hg1
  · intro i j he
    have hj : nextIndex i = j := Fin.ext (by rw [nextIndex_val,he,Nat.mod_eq_of_lt j.isLt])
    simp only [γ,Oval.z,(hu i).2.1,(hu j).1,he,F.p_one_eq_p_zero,hj]
  · intro i t ht he
    obtain ⟨w,hw,heq⟩ := he
    have hiff := (side_eq_sectionMap_iff F hk (i := i) ht hε.ne' (hh i t ht) hw).mp heq.symm
    rcases hiff.2 with ⟨rfl,ht⟩ | ⟨rfl,ht⟩
    · exact Or.inl ⟨rfl,ht⟩
    · exact Or.inr ⟨hlast,ht⟩

theorem Passage.section {V : Field} {p : Plane} {U S : Set Plane}
    (h : Passage V p p U S) {w : Plane} (hw : w ∈ S) (hw' : w ∈ U) : w = p := by
  obtain ⟨T,γ,_,h0,hT,_,hint,rfl⟩ := h
  obtain ⟨t,ht,rfl⟩ := hw
  rcases ht.1.eq_or_lt with he|ha
  · rwa [← he]
  rcases ht.2.eq_or_lt with he|hb
  · rwa [he]
  exact (hint t ⟨ha,hb⟩ hw').elim

end PolygonFlow

end Periodic
