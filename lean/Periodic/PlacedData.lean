-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
public import Periodic.Cells
@[expose] public section
noncomputable section

open Real Set

namespace Periodic.Shooting

variable {K : Kernel} {n m d : ℕ} {F G : List Letter} {g : ℝ → ℝ}

/-- The two words in traversal order, with the forward word listed first. -/
def allLetter (F G : List Letter) : Fin (F.length + G.length) → Letter :=
  Fin.append F.get G.get

@[simp] theorem allLetter_forward (F G : List Letter) (i : Fin F.length) :
    allLetter F G (Fin.castAdd G.length i) = F.get i :=
  Fin.append_left _ _ _

@[simp] theorem allLetter_backward (F G : List Letter) (j : Fin G.length) :
    allLetter F G (Fin.natAdd F.length j) = G.get j :=
  Fin.append_right _ _ _

theorem allLetter_valid (h : Words K n m F G) (i : Fin (F.length + G.length)) :
    (allLetter F G i).Valid K m := by
  apply h.2.2.1
  induction i using Fin.addCases with
  | left i =>
    rw [allLetter_forward]
    exact List.mem_append.mpr (.inl (List.get_mem F i))
  | right j =>
    rw [allLetter_backward]
    exact List.mem_append.mpr (.inr (List.get_mem G j))

/-- Give each node its letter's polynomial and the width that recovers its
amplitude under the signed change of time. -/
def placedData (h : Words K n m F G) {A : Nodes.Arcs g}
    (P : Nodes.Placement A F.length G.length) : Data m (F.length + G.length) g where
  τ := P.time
  ε i := Nodes.direction g (P.time i)
  w i := Nodes.weight g (P.time i) (allLetter F G i).a
  Q i := (allLetter F G i).Q
  hm := h.1
  hD _ _ hij := P.one_sub_cos_pos hij
  hε i := by
    rcases (P.coeff_ne_zero i).lt_or_gt with hi | hi
    · rw [Nodes.direction_of_neg hi, one_pow]
    · rw [Nodes.direction_of_pos hi]
      norm_num
  hw i := P.weight_pos i (allLetter_valid h i).1
  hQ i := (allLetter_valid h i).2.2.2.2.1
  hdeg i := by
    have hpos := (allLetter_valid h i).2.1
    obtain ⟨k, hk⟩ := (allLetter_valid h i).2.2.1
    omega
  hmax i := (allLetter_valid h i).2.2.2.1

/-- Even at a cut the distance to an interior node is strictly less than
one turn, so the only possible zero is at the node itself. -/
private theorem D_pos_on_turn {L : ℕ} {τ : Fin L → ℝ} {j : Fin L} {b t : ℝ}
    (ht : t ∈ Icc b (b + turn)) (hj : τ j ∈ Ioo b (b + turn)) (hne : t ≠ τ j) :
    0 < Profile.D τ j t := by
  have hdist : |t - τ j| < turn := abs_lt.mpr
    ⟨by linarith only [ht.1, hj.2], by linarith only [ht.2, hj.1]⟩
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hdist
  refine sub_pos.mpr ((cos_le_one _).lt_of_ne fun heq => hne ?_)
  exact sub_eq_zero.mp ((cos_eq_one_iff_of_lt_of_lt hlo hhi).mp heq)

/-- Realize both words on one turn. Along either closed shot, avoiding the
nodes of that word suffices for positivity of every cosine factor. -/
theorem exists_placedData (h : Words K n m F G) (hg : Trig d g) (hs : BothSigns g) :
    ∃ (b e : ℝ) (D : Data m (F.length + G.length) g),
      b < e ∧ e < b + turn ∧
      (∀ i, (allLetter F G i).Valid K m ∧ D.Q i = (allLetter F G i).Q ∧
        -(D.speed i) * g (D.τ i) = (allLetter F G i).a) ∧
      StrictMono (D.τ ∘ Fin.castAdd G.length) ∧
      (∀ i, 0 < D.speed (Fin.castAdd G.length i)) ∧
      (∀ i, D.τ (Fin.castAdd G.length i) ∈ Ioo b e) ∧
      (∀ t ∈ Icc b e, (∀ i, t ≠ D.τ (Fin.castAdd G.length i)) →
        ∀ j, 0 < Profile.D D.τ j t) ∧
      StrictAnti (D.τ ∘ Fin.natAdd F.length) ∧
      (∀ i, D.speed (Fin.natAdd F.length i) < 0) ∧
      (∀ i, D.τ (Fin.natAdd F.length i) ∈ Ioo e (b + turn)) ∧
      (∀ t ∈ Icc e (b + turn), (∀ i, t ≠ D.τ (Fin.natAdd F.length i)) →
        ∀ j, 0 < Profile.D D.τ j t) := by
  obtain ⟨A⟩ := Nodes.exists_arcs hg hs
  obtain ⟨P⟩ := A.exists_placement F.length G.length
  let D := placedData h P
  have hτ : D.τ = P.time := rfl
  have hspeed (i) : D.speed i = Nodes.direction g (P.time i) * D.w i := rfl
  have hf (i) : D.τ (Fin.castAdd G.length i) ∈ Ioo A.b A.e := by
    rw [hτ, P.time_forward]
    exact (P.forward_spec i).1
  have hb (i) : D.τ (Fin.natAdd F.length i) ∈ Ioo A.e (A.b + turn) := by
    rw [hτ, P.time_backward]
    exact (P.backward_spec i).1
  refine ⟨A.b, A.e, D, A.b_lt_e, A.e_lt_end, ?_, ?_, ?_, hf, ?_, ?_, ?_, hb, ?_⟩
  · intro i
    refine ⟨allLetter_valid h i, rfl, ?_⟩
    rw [hspeed, hτ, neg_mul, mul_comm, ← neg_mul, ← mul_assoc]
    exact P.scaled_sign i (allLetter F G i).a
  · rw [hτ, show P.time ∘ Fin.castAdd G.length = P.forward from funext P.time_forward]
    exact P.forward_strictMono
  · intro i
    rw [hspeed, P.time_forward, P.direction_forward, one_mul]
    exact D.hw _
  · intro t ht hne j
    apply D_pos_on_turn (τ := D.τ) (b := A.b) ⟨ht.1, ht.2.trans A.e_lt_end.le⟩ (P.time_mem j)
    induction j using Fin.addCases with
    | left i => exact hne i
    | right i => exact (ht.2.trans_lt (hb i).1).ne
  · rw [hτ, show P.time ∘ Fin.natAdd F.length = P.backward from funext P.time_backward]
    exact P.backward_strictAnti
  · intro i
    rw [hspeed, P.time_backward, P.direction_backward, neg_one_mul]
    exact neg_lt_zero.mpr (D.hw _)
  · intro t ht hne j
    apply D_pos_on_turn (τ := D.τ) (b := A.b) ⟨A.b_lt_e.le.trans ht.1, ht.2⟩ (P.time_mem j)
    induction j using Fin.addCases with
    | left i => exact ((hf i).2.trans_le ht.1).ne'
    | right i => exact hne i

end Periodic.Shooting
