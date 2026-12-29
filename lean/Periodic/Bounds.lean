-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
public import Periodic.Growth
@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Periodic

theorem Many.le_count {α : Type*} {p : α → Prop} {N : ℕ} (h : Many p N) :
    (N : ℕ∞) ≤ count p :=
  le_iSup_of_le N (le_iSup_of_le h le_rfl)

theorem count_le {α : Type*} {p : α → Prop} {B : ℕ∞}
    (h : ∀ N, Many p N → (N : ℕ∞) ≤ B) : count p ≤ B :=
  iSup_le fun N => iSup_le (h N)

theorem FieldDeg.mono {d e : ℕ} {V : Field} (h : FieldDeg d V) (le : d ≤ e) :
    FieldDeg e V := ⟨h.1.mono le, h.2.mono le⟩

theorem planar_le {V : Field} {d : ℕ} (hv : FieldDeg d V) :
    count (LimitCycle V) ≤ PlanarNumber d :=
  le_iSup_of_le V (le_iSup_of_le hv le_rfl)

theorem rigid_le_planar (d : ℕ) : RigidNumber d ≤ PlanarNumber d :=
  iSup_le fun _ => iSup_le fun h => planar_le h.2

theorem Nested.many {N : ℕ} {l h : ℝ} {V : Field} (hN : Nested V N l h) (hl : 0 ≤ l) :
    Many (LimitCycle V) N := by
  obtain ⟨r, hgraph, hord⟩ := hN
  refine ⟨fun i => range (radial (r i)), ?_, fun i => (hgraph i).2.2.2.1⟩
  have neq : ∀ i j, i < j → range (radial (r i)) ≠ range (radial (r j)) := by
    intro i j hij heq
    obtain ⟨t, ht⟩ := (show radial (r i) 0 ∈ range (radial (r j)) by
      rw [← heq]; exact mem_range_self _)
    have hj : 0 < r j t := hl.trans_lt ((hgraph j).2.2.1 t).1
    have hi : 0 < r i 0 := hl.trans_lt ((hgraph i).2.2.1 0).1
    have hc : r j t * cos t = r i 0 := by
      simpa [radial] using congrArg Prod.fst ht
    have hs : sin t = 0 := by
      have : r j t * sin t = 0 := by simpa [radial] using congrArg Prod.snd ht
      exact (mul_eq_zero.mp this).resolve_left hj.ne'
    have hc1 : cos t = 1 := by
      have hpos : 0 < cos t := pos_of_mul_pos_right (hc.symm ▸ hi : 0 < r j t * cos t) hj.le
      nlinarith [Real.sin_sq_add_cos_sq t]
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff t).mp hc1
    have ht0 : r j t = r j 0 := by
      have hp := (hgraph j).2.1.zsmul k 0
      simpa only [turn, zsmul_eq_mul, zero_add, hk] using hp
    rw [hc1, mul_one, ht0] at hc
    exact (hord i j hij 0).ne hc.symm
  intro i j h
  exact le_antisymm (le_of_not_gt fun hji => neq j i hji h.symm)
    (le_of_not_gt fun hij => neq i j hij h)

theorem nested_le {N d : ℕ} {l h : ℝ} {R : Scalar} (hr : Deg 1 (d-1) R)
    (hv : FieldDeg d (rigid R)) (hN : Nested (rigid R) N l h) (hl : 0 ≤ l) :
    (N : ℕ∞) ≤ RigidNumber d :=
  le_iSup_of_le R (le_iSup_of_le (show Deg 1 (d-1) R ∧ FieldDeg d (rigid R) from ⟨hr,hv⟩)
    (hN.many hl).le_count)

theorem rigid_comparison (h : RigidRealization) : RigidComparison := by
  intro n d f hf
  apply count_le
  intro N hN
  obtain ⟨R, hr, hv, hs⟩ := h n d f hf N hN 0 2 le_rfl (by norm_num) (by norm_num)
  exact nested_le hr hv hs le_rfl

theorem planar_finite (h : UniformFiniteness) (D : ℕ) (hD : 1 ≤ D) :
    ∃ B : ℕ, PlanarNumber D ≤ B := by
  obtain ⟨B, hB⟩ := h D hD
  exact ⟨B, iSup_le fun V => iSup_le (hB V)⟩

theorem scalar_uniform (h : UniformFiniteness) (hc : RigidComparison) (n d : ℕ) :
    ∃ B : ℕ, ∀ f, TrigEquation n d f → count (Isolated (Fixed f turn)) ≤ B := by
  obtain ⟨B, hB⟩ := planar_finite h (d+2*n+1) (by omega)
  exact ⟨B, fun f hf => (hc n d f hf).trans ((rigid_le_planar _).trans hB)⟩

theorem polygon_uniform (h : UniformFiniteness) (hc : PolygonComparison) (k p b : ℕ)
    (hk : 3 ≤ k) : ∃ M : ℕ, ∀ P B : Fin k → Scalar,
    (∀ i, Deg k p (P i)) → (∀ i, Deg k b (B i)) →
    count (Isolated (PiecewiseClosed P B)) ≤ M := by
  obtain ⟨M, hM⟩ := planar_finite h (k-1+b+max p (k-1+b)) (by omega)
  exact ⟨M, fun P B hp hb => (hc k p b hk P B hp hb).1.trans hM⟩

theorem center_lower (lu : LuPolynomial) (hc : CenterRealization) : CenterLower := by
  obtain ⟨a, ha, h⟩ := lu
  obtain ⟨N₀, h₀⟩ := eventually_atTop.1 h
  obtain ⟨c, hcpos, hd⟩ := rescale a ha
  refine ⟨c, hcpos, ?_⟩
  filter_upwards [hd (max N₀ 1)] with D hD
  obtain ⟨d, hd, hdeg, hcount⟩ := hD
  obtain ⟨B, N, hB, hN, hp⟩ := h₀ d (by omega)
  have hA : Poly d (fun t => t - 1/2) := by
    refine ⟨Polynomial.X - Polynomial.C (1/2), ?_, fun x => by simp⟩
    apply (Polynomial.natDegree_sub_le ..).trans
    simp only [Polynomial.natDegree_X, Polynomial.natDegree_C]
    omega
  have hg : 0 ≤ growth c D := Real.rpow_nonneg (by positivity) _
  have hn : 2 ≤ N := by
    exact_mod_cast (show (2:ℝ) ≤ N by linarith)
  obtain ⟨V, hV, hr, hz, _, hm⟩ := hc d N _ _ hn hA hB hp
  refine ⟨V, N-1, hV.mono hdeg, hr, hz, ?_, hm⟩
  rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  linarith

end Periodic
