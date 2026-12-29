-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
@[expose] public section
noncomputable section

open Real Set Topology

namespace Periodic.Nodes

variable {d : ℕ} {g : ℝ → ℝ}

private theorem continuous_on_circle {k : ℕ} {f : Scalar} (hf : Deg k d f) :
    Continuous (fun t : ℝ => f (cos t) (sin t)) := by
  induction hf with
  | const => exact continuous_const
  | fst => exact continuous_cos
  | snd => exact continuous_sin
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂
  | mul _ _ ih₁ ih₂ => exact ih₁.mul ih₂
  | mono _ _ ih => exact ih

theorem trig_continuous (hg : Trig d g) : Continuous g := by
  obtain ⟨f, hf, h⟩ := hg
  rw [show g = fun t => f (cos t) (sin t) from funext h]
  exact continuous_on_circle hf

theorem trig_periodic (hg : Trig d g) : Function.Periodic g (2 * π) := by
  obtain ⟨f, _, h⟩ := hg
  intro t
  rw [h, h, cos_add_two_pi, sin_add_two_pi]

/-- Two open arcs in a single turn. Even their closures stay strictly inside
the respective shooting intervals and avoid the zeros of the coefficient. -/
structure Arcs (g : ℝ → ℝ) where
  b : ℝ
  e : ℝ
  b_lt_e : b < e
  e_lt_end : e < b + 2 * π
  negLeft : ℝ
  negRight : ℝ
  posLeft : ℝ
  posRight : ℝ
  neg_lt : negLeft < negRight
  pos_lt : posLeft < posRight
  negative : Icc negLeft negRight ⊆ Ioo b e ∩ {t | g t < 0}
  positive : Icc posLeft posRight ⊆ Ioo e (b + 2 * π) ∩ {t | 0 < g t}

theorem Arcs.negArc (A : Arcs g) :
    Ioo A.negLeft A.negRight ⊆ Ioo A.b A.e ∩ {t | g t < 0} :=
  Ioo_subset_Icc_self.trans A.negative

theorem Arcs.posArc (A : Arcs g) :
    Ioo A.posLeft A.posRight ⊆ Ioo A.e (A.b + 2 * π) ∩ {t | 0 < g t} :=
  Ioo_subset_Icc_self.trans A.positive

theorem Arcs.disjoint (A : Arcs g) :
    Disjoint (Ioo A.negLeft A.negRight) (Ioo A.posLeft A.posRight) :=
  Set.disjoint_left.mpr fun _ hx hy => (A.negArc hx).1.2.not_ge (A.posArc hy).1.1.le

private theorem closed_subinterval {s : Set ℝ} {x : ℝ} (h : s ∈ 𝓝 x) :
    ∃ l r, l < r ∧ Icc l r ⊆ s := by
  obtain ⟨l, r, _, hxr, hs⟩ := exists_Icc_mem_subset_of_mem_nhds h
  exact ⟨l, r, (Icc_mem_nhds_iff.mp hxr).1.trans (Icc_mem_nhds_iff.mp hxr).2, hs⟩

/-- Translate a positive point into the turn starting at a negative point.
The two points leave a gap on each side in which to choose the cuts. -/
theorem arcs_of_continuous_periodic (hc : Continuous g) (hp : Function.Periodic g (2 * π))
    (hs : BothSigns g) : Nonempty (Arcs g) := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := hs
  obtain ⟨k, hk, _⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos y x
  let z := y - k • (2 * π)
  have hz : 0 < g z := by
    dsimp [z]
    rwa [hp.sub_zsmul_eq k]
  have hxz : x < z := hk.1.lt_of_ne fun h => hx.not_ge (h.symm ▸ hz.le)
  obtain ⟨b, hzb, hbx⟩ := exists_between (sub_lt_iff_lt_add.mpr hk.2)
  obtain ⟨e, hxe, hez⟩ := exists_between hxz
  have hend : z < b + 2 * π := sub_lt_iff_lt_add.mp hzb
  obtain ⟨l, r, hlr, hneg⟩ := closed_subinterval
    ((isOpen_Ioo.inter (isOpen_lt hc continuous_const)).mem_nhds
      (show x ∈ Ioo b e ∩ {t | g t < 0} from ⟨⟨hbx, hxe⟩, hx⟩))
  obtain ⟨u, v, huv, hpos⟩ := closed_subinterval
    ((isOpen_Ioo.inter (isOpen_lt continuous_const hc)).mem_nhds
      (show z ∈ Ioo e (b + 2 * π) ∩ {t | 0 < g t} from ⟨⟨hez, hend⟩, hz⟩))
  exact ⟨⟨b, e, hbx.trans hxe, hez.trans hend, l, r, u, v, hlr, huv, hneg, hpos⟩⟩

theorem exists_arcs (hg : Trig d g) (hs : BothSigns g) : Nonempty (Arcs g) :=
  arcs_of_continuous_periodic (trig_continuous hg) (trig_periodic hg) hs

/-- Sort a finite subset of an open interval in its natural order. -/
theorem exists_ordered_nodes {l r : ℝ} (hlr : l < r) (n : ℕ) :
    ∃ t : Fin n ↪o ℝ, ∀ i, t i ∈ Ioo l r := by
  obtain ⟨s, hs, hn⟩ := (Ioo_infinite hlr).exists_subset_card_eq n
  exact ⟨s.orderEmbOfFin hn, fun i => hs (s.orderEmbOfFin_mem hn i)⟩

/-- Each list is indexed in the order in which the corresponding shot meets its nodes. -/
structure Placement (A : Arcs g) (n m : ℕ) where
  forward : Fin n → ℝ
  backward : Fin m → ℝ
  forward_strictMono : StrictMono forward
  backward_strictAnti : StrictAnti backward
  forward_mem : ∀ i, forward i ∈ Ioo A.negLeft A.negRight
  backward_mem : ∀ j, backward j ∈ Ioo A.posLeft A.posRight

theorem Arcs.exists_placement (A : Arcs g) (n m : ℕ) : Nonempty (Placement A n m) := by
  obtain ⟨f, hf⟩ := exists_ordered_nodes A.neg_lt n
  obtain ⟨p, hp⟩ := exists_ordered_nodes A.pos_lt m
  exact ⟨⟨f, p ∘ Fin.rev, f.strictMono, p.strictMono.comp_strictAnti Fin.rev_strictAnti,
    hf, fun j => hp j.rev⟩⟩

/-- Distinct points strictly inside one turn cannot differ by a multiple of the period. -/
theorem one_sub_cos_sub_pos {b x y : ℝ} (hx : x ∈ Ioo b (b + 2 * π))
    (hy : y ∈ Ioo b (b + 2 * π)) (hxy : x ≠ y) : 0 < 1 - cos (x - y) := by
  have hlo : -(2 * π) < x - y := by linarith [hx.1, hy.2]
  have hhi : x - y < 2 * π := by linarith [hx.2, hy.1]
  refine sub_pos.mpr ((cos_le_one _).lt_of_ne fun h => hxy ?_)
  exact sub_eq_zero.mp ((cos_eq_one_iff_of_lt_of_lt hlo hhi).mp h)

namespace Placement

variable {A : Arcs g} {n m : ℕ} (P : Placement A n m)

theorem forward_spec (i : Fin n) : P.forward i ∈ Ioo A.b A.e ∧ g (P.forward i) < 0 :=
  A.negArc (P.forward_mem i)

theorem backward_spec (j : Fin m) :
    P.backward j ∈ Ioo A.e (A.b + 2 * π) ∧ 0 < g (P.backward j) :=
  A.posArc (P.backward_mem j)

theorem forward_lt_backward (i : Fin n) (j : Fin m) : P.forward i < P.backward j :=
  (P.forward_spec i).1.2.trans (P.backward_spec j).1.1

/-- Index all nodes by first listing the forward shot and then the backward shot. -/
def time : Fin (n + m) → ℝ := Fin.append P.forward P.backward

@[simp] theorem time_forward (i : Fin n) : P.time (Fin.castAdd m i) = P.forward i :=
  Fin.append_left _ _ _

@[simp] theorem time_backward (j : Fin m) : P.time (Fin.natAdd n j) = P.backward j :=
  Fin.append_right _ _ _

theorem time_injective : Function.Injective P.time :=
  Fin.append_injective_iff.mpr ⟨P.forward_strictMono.injective, P.backward_strictAnti.injective,
    fun i j => (P.forward_lt_backward i j).ne⟩

theorem time_mem (i : Fin (n + m)) : P.time i ∈ Ioo A.b (A.b + 2 * π) := by
  induction i using Fin.addCases with
  | left i =>
    rw [P.time_forward]
    exact ⟨(P.forward_spec i).1.1, (P.forward_spec i).1.2.trans A.e_lt_end⟩
  | right j =>
    rw [P.time_backward]
    exact ⟨A.b_lt_e.trans (P.backward_spec j).1.1, (P.backward_spec j).1.2⟩

theorem coeff_ne_zero (i : Fin (n + m)) : g (P.time i) ≠ 0 := by
  induction i using Fin.addCases with
  | left i =>
    rw [P.time_forward]
    exact (P.forward_spec i).2.ne
  | right j =>
    rw [P.time_backward]
    exact (P.backward_spec j).2.ne'

theorem one_sub_cos_pos {i j : Fin (n + m)} (hij : i ≠ j) :
    0 < 1 - cos (P.time i - P.time j) :=
  one_sub_cos_sub_pos (P.time_mem i) (P.time_mem j) (P.time_injective.ne hij)

end Placement

/-- The local coordinate increases in the direction opposite to the sign of g. -/
def direction (g : ℝ → ℝ) (t : ℝ) : ℝ := -Real.sign (g t)

/-- The width scale for an elementary map of amplitude a at time t. -/
def weight (g : ℝ → ℝ) (t a : ℝ) : ℝ := a / |g t|

theorem direction_of_neg {t : ℝ} (ht : g t < 0) : direction g t = 1 := by
  rw [direction, Real.sign_of_neg ht, neg_neg]

theorem direction_of_pos {t : ℝ} (ht : 0 < g t) : direction g t = -1 := by
  rw [direction, Real.sign_of_pos ht]

theorem neg_coeff_mul_direction (g : ℝ → ℝ) (t : ℝ) :
    -g t * direction g t = |g t| := by
  rcases lt_trichotomy (g t) 0 with h | h | h
  · rw [direction_of_neg h, mul_one, abs_of_neg h]
  · simp [h]
  · rw [direction_of_pos h, mul_neg_one, neg_neg, abs_of_pos h]

theorem weight_pos {t a : ℝ} (ht : g t ≠ 0) (ha : 0 < a) : 0 < weight g t a :=
  div_pos ha (abs_pos.mpr ht)

theorem scaled_sign {t : ℝ} (ht : g t ≠ 0) (a : ℝ) :
    -g t * direction g t * weight g t a = a := by
  rw [neg_coeff_mul_direction, weight, mul_div_cancel₀ _ (abs_ne_zero.mpr ht)]

namespace Placement

variable {A : Arcs g} {n m : ℕ} (P : Placement A n m)

@[simp] theorem direction_forward (i : Fin n) : direction g (P.forward i) = 1 :=
  direction_of_neg (P.forward_spec i).2

@[simp] theorem direction_backward (j : Fin m) : direction g (P.backward j) = -1 :=
  direction_of_pos (P.backward_spec j).2

theorem weight_pos (i : Fin (n + m)) {a : ℝ} (ha : 0 < a) : 0 < weight g (P.time i) a :=
  Nodes.weight_pos (P.coeff_ne_zero i) ha

theorem scaled_sign (i : Fin (n + m)) (a : ℝ) :
    -g (P.time i) * direction g (P.time i) * weight g (P.time i) a = a :=
  Nodes.scaled_sign (P.coeff_ne_zero i) a

/-- At the node, multiplying the coefficient by the slope of the local time
change recovers the prescribed amplitude for every nonzero scale. -/
theorem rescaled_coeff (i : Fin (n + m)) (a : ℝ) {N : ℝ} (hN : N ≠ 0) :
    -N * g (P.time i) * (direction g (P.time i) * weight g (P.time i) a / N) = a := by
  calc
    _ = -g (P.time i) * direction g (P.time i) * weight g (P.time i) a := by field_simp
    _ = a := P.scaled_sign i a

end Placement

/-- The cuts and arcs work for all list lengths. For fixed lengths the same
nodes work for every assignment of positive amplitudes. -/
theorem exists_nodes (hg : Trig d g) (hs : BothSigns g) :
    ∃ A : Arcs g, ∀ n m : ℕ, ∃ P : Placement A n m,
      (∀ i j, i ≠ j → 0 < 1 - cos (P.time i - P.time j)) ∧
      ∀ a : Fin (n + m) → ℝ, (∀ i, 0 < a i) → ∀ i,
        0 < weight g (P.time i) (a i) ∧
        -g (P.time i) * direction g (P.time i) * weight g (P.time i) (a i) = a i := by
  obtain ⟨A⟩ := exists_arcs hg hs
  refine ⟨A, fun n m => ?_⟩
  obtain ⟨P⟩ := A.exists_placement n m
  exact ⟨P, fun _ _ hij => P.one_sub_cos_pos hij,
    fun a ha i => ⟨P.weight_pos i (ha i), P.scaled_sign i (a i)⟩⟩

end Periodic.Nodes
