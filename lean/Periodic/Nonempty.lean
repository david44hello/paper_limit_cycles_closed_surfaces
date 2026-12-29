-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Periodic

/-- A valid letter strictly increases every positive input. -/
theorem Letter.Valid.lt_step {K : Kernel} {m : ℕ} {p : Letter}
    (hp : Letter.Valid K m p) {z : ℝ} (hz : 0 < z) : z < p.step z := by
  obtain ⟨ha, -, -, -, hQ, hstep⟩ := hp
  obtain ⟨-, Z, hbot, htop, hZ⟩ := hstep z hz
  have hmono : StrictMono Z := by
    apply strictMono_of_deriv_pos
    intro s
    obtain ⟨hpos, hderiv⟩ := hZ s
    rw [hderiv.deriv]
    apply mul_pos ha
    cases K with
    | reciprocal => exact one_div_pos.mpr (add_pos_of_pos_of_nonneg hpos (hQ s))
    | radical => exact sub_pos.mpr (Real.lt_sqrt_of_sq_lt (lt_add_of_pos_left _ hpos))
  -- The two finite values retain a strict gap between the limiting values.
  calc
    z ≤ Z 0 := le_of_tendsto hbot ((eventually_le_atBot 0).mono fun _ hs => hmono.monotone hs)
    _ < Z 1 := hmono zero_lt_one
    _ ≤ p.step z := ge_of_tendsto htop ((eventually_ge_atTop 1).mono fun _ hs => hmono.monotone hs)

/-- Every nonempty composition of valid letters strictly increases positive inputs. -/
theorem lt_word {K : Kernel} {m : ℕ} {w : List Letter}
    (hw : ∀ p ∈ w, Letter.Valid K m p) (hne : w ≠ []) {z : ℝ} (hz : 0 < z) :
    z < word w z := by
  induction w generalizing z with
  | nil => exact (hne rfl).elim
  | cons p w ih =>
    have hstep := (hw p List.mem_cons_self).lt_step hz
    by_cases htail : w = []
    · subst w
      exact hstep
    · exact hstep.trans (ih (fun q hq => hw q (List.mem_cons_of_mem p hq)) htail (hz.trans hstep))

/-- A word of valid letters preserves positivity, including the empty word. -/
theorem word_pos {K : Kernel} {m : ℕ} {w : List Letter}
    (hw : ∀ p ∈ w, Letter.Valid K m p) {z : ℝ} (hz : 0 < z) : 0 < word w z := by
  by_cases hne : w = []
  · subst w
    exact hz
  · exact hz.trans (lt_word hw hne hz)

/-- At a positive crossing, the identity cannot agree with a nonempty word.
The total length bound excludes two empty words. -/
theorem words_nonempty {K : Kernel} {n m : ℕ} {F G : List Letter}
    (h : Words K n m F G) (hn : 1 ≤ n) : F ≠ [] ∧ G ≠ [] := by
  obtain ⟨-, hlen, hv, f, -, hcross⟩ := h
  have hcount : 0 < 2 ^ n - 1 :=
    Nat.sub_pos_of_lt (one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (Nat.ne_of_gt hn))
  obtain ⟨hz, heq, -⟩ := hcross ⟨0, hcount⟩
  constructor
  · intro hF
    subst F
    have hG : G ≠ [] := by
      rintro rfl
      simp at hlen
    exact (lt_word (fun p hp => hv p (List.mem_append_right _ hp)) hG hz).ne heq
  · intro hG
    subst G
    have hF : F ≠ [] := by
      rintro rfl
      simp at hlen
    exact (lt_word (fun p hp => hv p (List.mem_append_left _ hp)) hF hz).ne heq.symm

end Periodic
