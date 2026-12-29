-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
public import Periodic.Shot
@[expose] public section
noncomputable section
open Set
namespace Periodic.Shooting

private theorem word_cons (p : Letter) (w : List Letter) :
    word (p :: w) = word w ∘ p.step := rfl

/-- The midpoint between the first two nodes separates the first node from all
the others, even when the two pieces of the shot include their common endpoint. -/
private theorem cut_after_first {n : ℕ} [NeZero n] (t : Fin (n+1) → ℝ) {a b : ℝ}
    (horder : (a < b ∧ StrictMono t) ∨ (b < a ∧ StrictAnti t))
    (hmem : ∀ i, t i ∈ uIoo a b) :
    ∃ c, c ∈ uIoo a b ∧ t 0 ∈ uIoo a c ∧ (∀ i : Fin n, t i.succ ∈ uIoo c b) ∧
      (∀ i : Fin n, t i.succ ∉ uIcc a c) ∧ t 0 ∉ uIcc c b := by
  let k := (0 : Fin n).succ
  have h₀ : 0 < k := Fin.succ_pos _
  have hk (i : Fin n) : k ≤ i.succ := Fin.strictMono_succ.monotone (Fin.zero_le i)
  rcases horder with ⟨hab, hm⟩ | ⟨hba, hm⟩
  · rw [uIoo_of_lt hab] at hmem
    let c := (t 0 + t k) / 2
    have hc : t 0 < c := left_lt_add_div_two.mpr (hm h₀)
    have hs (i : Fin n) : c < t i.succ :=
      (add_div_two_lt_right.mpr (hm h₀)).trans_le (hm.monotone (hk i))
    have hac := (hmem 0).1.trans hc
    have hcb := (hs 0).trans (hmem k).2
    refine ⟨c, mem_uIoo_of_lt hac hcb, mem_uIoo_of_lt (hmem 0).1 hc,
      fun i => mem_uIoo_of_lt (hs i) (hmem _).2, ?_, ?_⟩
    · rw [uIcc_of_lt hac]
      exact fun i hi => (hs i).not_ge hi.2
    · rw [uIcc_of_lt hcb]
      exact fun hi => hc.not_ge hi.1
  · rw [uIoo_of_gt hba] at hmem
    let c := (t k + t 0) / 2
    have hc : c < t 0 := add_div_two_lt_right.mpr (hm h₀)
    have hs (i : Fin n) : t i.succ < c :=
      (hm.antitone (hk i)).trans_lt (left_lt_add_div_two.mpr (hm h₀))
    have hca := hc.trans (hmem 0).2
    have hbc := (hmem k).1.trans (hs 0)
    refine ⟨c, mem_uIoo_of_gt hbc hca, mem_uIoo_of_gt hc (hmem 0).2,
      fun i => mem_uIoo_of_gt (hmem _).1 (hs i), ?_, ?_⟩
    · rw [uIcc_of_gt hca]
      exact fun i hi => (hs i).not_ge hi.1
    · rw [uIcc_of_gt hbc]
      exact fun hi => hc.not_ge hi.2

/-- A shot through a nonempty word of ordered nodes is the composition of the
passes on its successive cells, in the direction of traversal. -/
theorem pass_word {m L : ℕ} {g : ℝ → ℝ} (D : Data m L g) {V : Family}
    (w : List Letter) (hw : w ≠ []) (I : Fin w.length → Fin L) (a b : ℝ)
    (horder : (a < b ∧ StrictMono (D.τ ∘ I) ∧ ∀ i, 0 < D.speed (I i)) ∨
      (b < a ∧ StrictAnti (D.τ ∘ I) ∧ ∀ i, D.speed (I i) < 0))
    (hmem : ∀ i, D.τ (I i) ∈ uIoo a b)
    (hsep : ∀ t ∈ uIcc a b, (∀ i, t ≠ D.τ (I i)) → ∀ j, 0 < Profile.D D.τ j t)
    (hstep : ∀ i : Fin w.length, ∀ x y : ℝ, Cell D (I i) x y → Pass V x y (w.get i).step) :
    Pass V a b (word w) := by
  induction w generalizing a with
  | nil => exact (hw rfl).elim
  | cons p w ih =>
    -- On the first cell, avoiding its node suffices to avoid every node of the shot.
    have first (c : ℝ) (hc : c ∈ uIcc a b) (h₀ : D.τ (I 0) ∈ uIoo a c)
        (hs : ∀ i : Fin w.length, D.τ (I i.succ) ∉ uIcc a c) : Pass V a c p.step := by
      apply hstep 0 a c
      have hpos : 0 < (D.τ (I 0) - a) / D.speed (I 0) ∧
          0 < (c - D.τ (I 0)) / D.speed (I 0) := by
        rcases horder with ⟨hab, _, hv⟩ | ⟨hba, _, hv⟩
        · rw [uIcc_of_lt hab] at hc
          rw [uIoo_of_le hc.1] at h₀
          exact ⟨div_pos (sub_pos.mpr h₀.1) (hv 0), div_pos (sub_pos.mpr h₀.2) (hv 0)⟩
        · rw [uIcc_of_gt hba] at hc
          rw [uIoo_of_ge hc.2] at h₀
          exact ⟨div_pos_of_neg_of_neg (sub_neg.mpr h₀.2) (hv 0),
            div_pos_of_neg_of_neg (sub_neg.mpr h₀.1) (hv 0)⟩
      refine ⟨hpos.1, hpos.2, ?_⟩
      intro t ht j hne
      apply hsep t (uIcc_subset_uIcc_left hc ht) _ j
      exact Fin.cases hne (fun i he => hs i (he ▸ ht))
    by_cases hempty : w = []
    · subst w
      exact first b right_mem_uIcc (hmem 0) (fun i => Fin.elim0 i)
    have : NeZero w.length := ⟨by simpa using hempty⟩
    obtain ⟨c, hc, h₀, hs, hout, hfirst⟩ :=
      cut_after_first (n := w.length) (D.τ ∘ I)
        (horder.imp (fun h => ⟨h.1, h.2.1⟩) (fun h => ⟨h.1, h.2.1⟩)) hmem
    have hcut := uIoo_subset_uIcc_self hc
    rw [word_cons]
    refine (first c hcut h₀ hout).comp (ih hempty (fun i => I i.succ) c ?_ hs ?_ ?_) hcut
    · rcases horder with ⟨hab, hm, hv⟩ | ⟨hba, hm, hv⟩
      · rw [uIoo_of_lt hab] at hc
        exact Or.inl ⟨hc.2, hm.comp Fin.strictMono_succ, fun i => hv i.succ⟩
      · rw [uIoo_of_gt hba] at hc
        exact Or.inr ⟨hc.1, hm.comp_strictMono Fin.strictMono_succ, fun i => hv i.succ⟩
    · -- The first node lies strictly outside the closed remaining arc.
      intro t ht hne
      apply hsep t (uIcc_subset_uIcc_right hcut ht)
      change D.τ (I 0) ∉ uIcc c b at hfirst
      exact Fin.cases (fun he => hfirst (he ▸ ht)) hne
    · exact fun i => hstep i.succ

end Periodic.Shooting
