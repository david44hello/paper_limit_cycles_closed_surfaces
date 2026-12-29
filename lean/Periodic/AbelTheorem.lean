-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.CellFlow
public import Periodic.PlacedData
public import Periodic.Partition
public import Periodic.Produce
public import Periodic.Nonempty
public import Periodic.Rigid
public import Periodic.WordAssembly
@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Periodic

open Shooting

/-- Two shots, traversed in opposite directions, realize the selected
simple intersections of the composition words. -/
theorem realization (flow : AnalyticIVP) (dep : Stability.FirstVariation) :
    WordAssembly.FiniteRealization := by
  intro K n m F G hn hw e g hg hs d hd
  obtain ⟨hf,hg'⟩ := words_nonempty hw hn
  obtain ⟨b,c,D,hb,hc,hletters,hfm,hfp,hft,hfs,hgm,hgn,hgt,hgs⟩ :=
    exists_placedData hw hg hs
  have cell (i : Fin (F.length+G.length)) (a t : ℝ) (hi : Cell D i a t) :
      Pass (D.V K) a t (allLetter F G i).step := by
    obtain ⟨hv,hQ,ha⟩ := hletters i
    exact D.pass_cell K i dep hg.continuous hi hv hQ ha
  have h₁ : Pass (D.V K) b c (word F) := by
    apply pass_word D F hf (Fin.castAdd G.length) b c (Or.inl ⟨hb,hfm,hfp⟩)
    · simpa only [Set.uIoo,min_eq_left hb.le,max_eq_right hb.le] using hft
    · rw [uIcc_of_le hb.le]
      exact hfs
    · intro i a t hi
      simpa only [allLetter_forward] using cell (Fin.castAdd G.length i) a t hi
  have h₂ : Pass (D.V K) (b+turn) c (word G) := by
    apply pass_word D G hg' (Fin.natAdd F.length) (b+turn) c (Or.inr ⟨hc,hgm,hgn⟩)
    · simpa only [Set.uIoo,min_eq_right hc.le,max_eq_left hc.le] using hgt
    · rw [uIcc_of_ge hc.le]
      exact hgs
    · intro i a t hi
      simpa only [allLetter_backward] using cell (Fin.natAdd F.length i) a t hi
  obtain ⟨N,hmatch,hN⟩ :=
    ((matching hb hc h₁ h₂ hw.2.2.2).and (eventually_gt_atTop (0:ℝ))).exists
  have hreal := produce (K := K) (b := b) flow hg hs (D.trig_H N) (D.H_pos hN) hN hd hmatch
  cases K <;> exact hreal

theorem trigonometric_lower (flow : AnalyticIVP) (dep : Stability.FirstVariation)
    (lu : LuWords) : TrigLower :=
  WordAssembly.trigLower lu (realization flow dep)

theorem rigid_growth (flow : AnalyticIVP) (iso : SimpleSection) (dep : Stability.FirstVariation)
    (lu : LuWords) : RigidLower :=
  rigid_lower (rigid_realization flow iso) (trigonometric_lower flow dep lu)

end Periodic
