-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
public import Periodic.AbelUniqueness
public import Periodic.Flow
public import Periodic.Nodes
public import Periodic.Ordering
public import Periodic.Profile
@[expose] public section
noncomputable section

open Real Set

namespace Periodic.OneSign

variable {d e : ℕ} {g h : ℝ → ℝ}

/-- A function with equal endpoints and derivative of one weak sign is constant.
Uniqueness of the derivative within the interval includes the two endpoints. -/
private theorem zero_derivative_of_closed {F D : ℝ → ℝ}
    (hd : ∀ t ∈ Icc 0 turn, HasDerivAt F (D t) t) (hclose : F turn = F 0)
    (hs : (∀ t ∈ Icc 0 turn, 0 ≤ D t) ∨ (∀ t ∈ Icc 0 turn, D t ≤ 0)) :
    ∀ t ∈ Icc 0 turn, D t = 0 := by
  have hc : ContinuousOn F (Icc 0 turn) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hd' : ∀ t ∈ interior (Icc 0 turn),
      HasDerivWithinAt F (D t) (interior (Icc 0 turn)) t :=
    fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt
  have h₀ := left_mem_Icc.mpr turn_pos.le
  have hT := right_mem_Icc.mpr turn_pos.le
  have hconst : ∀ t ∈ Icc 0 turn, F t = F 0 := by
    rcases hs with hp | hn
    · have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 turn) hc hd'
        (fun t ht => hp t (interior_subset ht))
      exact fun t ht => le_antisymm ((hm ht hT ht.2).trans_eq hclose) (hm h₀ ht ht.1)
    · have hm := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 turn) hc hd'
        (fun t ht => hn t (interior_subset ht))
      exact fun t ht => le_antisymm (hm h₀ ht ht.1) (hclose.symm.trans_le (hm ht hT ht.2))
  intro t ht
  have hz : HasDerivWithinAt F 0 (Icc 0 turn) t :=
    (hasDerivAt_const t (F 0)).hasDerivWithinAt.congr_of_mem hconst ht
  exact (uniqueDiffOn_Icc turn_pos t ht).eq_deriv _ (hd t ht).hasDerivWithinAt hz

/-- A continuous nonvanishing factor preserves or reverses the weak sign of the
coefficient throughout the turn. The product cannot be the derivative of a
closed path, since a nonzero value of the coefficient translates into the turn. -/
private theorem no_closed_primitive (hg : Trig d g)
    (hs : (∀ t, 0 ≤ g t) ∨ (∀ t, g t ≤ 0)) (hn : ∃ t, g t ≠ 0)
    {F w : ℝ → ℝ} (hc : ContinuousOn w (Icc 0 turn))
    (hw : ∀ t ∈ Icc 0 turn, w t ≠ 0)
    (hd : ∀ t ∈ Icc 0 turn, HasDerivAt F (g t * w t) t)
    (hclose : F turn = F 0) : False := by
  have hsign : (∀ t ∈ Icc 0 turn, 0 ≤ w t) ∨ (∀ t ∈ Icc 0 turn, w t ≤ 0) := by
    by_contra! hboth
    obtain ⟨⟨a, ha, hneg⟩, ⟨b, hb, hpos⟩⟩ := hboth
    obtain ⟨t, ht, he⟩ := isPreconnected_Icc.intermediate_value ha hb hc
      (show (0 : ℝ) ∈ Icc (w a) (w b) from ⟨hneg.le, hpos.le⟩)
    exact hw t ht he
  have hz : ∀ t ∈ Icc 0 turn, g t * w t = 0 := by
    apply zero_derivative_of_closed (D := fun t => g t * w t) hd hclose
    rcases hs with hp | hn' <;> rcases hsign with hwp | hwn
    · exact Or.inl fun t ht => mul_nonneg (hp t) (hwp t ht)
    · exact Or.inr fun t ht => mul_nonpos_of_nonneg_of_nonpos (hp t) (hwn t ht)
    · exact Or.inr fun t ht => mul_nonpos_of_nonpos_of_nonneg (hn' t) (hwp t ht)
    · exact Or.inl fun t ht => mul_nonneg_of_nonpos_of_nonpos (hn' t) (hwn t ht)
  obtain ⟨s, hne⟩ := hn
  obtain ⟨k, hk, _⟩ := existsUnique_sub_zsmul_mem_Ico turn_pos s 0
  have ht : s - k • turn ∈ Icc 0 turn := ⟨hk.1, by simpa using hk.2.le⟩
  have hp : Function.Periodic g turn := Nodes.trig_periodic hg
  exact mul_ne_zero (show g (s - k • turn) ≠ 0 by rwa [hp.sub_zsmul_eq k])
    (hw _ ht) (hz _ ht)

/-- Distinct solutions, including the zero solution, keep their initial order.
The degree bounds on the two coefficients may be different. -/
private theorem paths_ne {A B u v : ℝ → ℝ} (hA : Trig d A) (hB : Trig e B)
    (hu : Solves (abel A B) 0 turn u) (hv : Solves (abel A B) 0 turn v)
    (hne : u 0 ≠ v 0) : ∀ t ∈ Icc 0 turn, u t ≠ v t := by
  have ha := analyticEquation (abel_trig (Profile.trig_mono hA (le_max_left d e))
    (Profile.trig_mono hB (le_max_right d e)))
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact fun t ht => (order_paths hu hv (fun _ _ => ha _) hlt t ht).ne
  · exact fun t ht => (order_paths hv hu (fun _ _ => ha _) hgt t ht).ne'

/-- Subtract the equations in the coordinate P. The common term cancels,
and injectivity of Q keeps the remaining factor away from zero, even for
solutions on opposite sides of the zero graph. -/
private theorem unique_of_transform {A B : ℝ → ℝ} {a b : ℕ}
    (hA : Trig a A) (hB : Trig b B) (hg : Trig d g)
    (hs : (∀ t, 0 ≤ g t) ∨ (∀ t, g t ≤ 0)) (hn : ∃ t, g t ≠ 0)
    (P Q C : ℝ → ℝ) (hinj : Function.Injective Q)
    (hcont : ∀ z, z ≠ 0 → ContinuousAt Q z)
    (hder : ∀ (u : ℝ → ℝ) (t : ℝ), HasDerivAt u (abel A B t (u t)) t → u t ≠ 0 →
      HasDerivAt (fun s => P (u s)) (C t - g t * Q (u t)) t) :
    ∀ x y, x ≠ 0 → y ≠ 0 → Fixed (abel A B) turn x → Fixed (abel A B) turn y → x = y := by
  rintro x y hx hy ⟨u, hu, hu₀, huT⟩ ⟨v, hv, hv₀, hvT⟩
  by_contra hxy
  have hz : Solves (abel A B) 0 turn (fun _ => 0) := by
    intro t _
    simpa [abel] using hasDerivAt_const t (0 : ℝ)
  have hnu : ∀ t ∈ Icc 0 turn, u t ≠ 0 :=
    paths_ne hA hB hu hz (by simpa only [hu₀] using hx)
  have hnv : ∀ t ∈ Icc 0 turn, v t ≠ 0 :=
    paths_ne hA hB hv hz (by simpa only [hv₀] using hy)
  have hne := paths_ne hA hB hu hv (by rwa [hu₀, hv₀])
  refine no_closed_primitive hg hs hn (F := fun t => P (u t) - P (v t))
    (w := fun t => Q (v t) - Q (u t)) ?_ ?_ ?_ ?_
  · intro t ht
    exact (((hcont _ (hnv t ht)).comp (hv t ht).continuousAt).sub
      ((hcont _ (hnu t ht)).comp (hu t ht).continuousAt)).continuousWithinAt
  · exact fun t ht => sub_ne_zero.mpr fun he => hne t ht (hinj he.symm)
  · intro t ht
    exact ((hder u t (hu t ht) (hnu t ht)).sub
      (hder v t (hv t ht) (hnv t ht))).congr_deriv (by ring)
  · rw [huT, hvT, hu₀, hv₀]

/-- With the cubic coefficient prescribed, the reciprocal has derivative
`-h - g * x`. Thus at most one nonzero initial value closes after one turn. -/
theorem cubic_unique (hg : Trig d g) (hs : (∀ t, 0 ≤ g t) ∨ (∀ t, g t ≤ 0))
    (hn : ∃ t, g t ≠ 0) (hh : Trig e h) :
    ∀ x y, x ≠ 0 → y ≠ 0 → Fixed (abel g h) turn x → Fixed (abel g h) turn y → x = y := by
  refine unique_of_transform hg hh hg hs hn (fun z => z⁻¹) id (-h)
    Function.injective_id (fun _ _ => continuousAt_id) ?_
  intro u t hu hne
  apply (hu.inv hne).congr_deriv
  simp only [abel, Pi.neg_apply, id_eq]
  field_simp
  ring

/-- With the quadratic coefficient prescribed, half the squared reciprocal
has derivative `-h - g / x`. This also compares solutions of opposite signs. -/
theorem quadratic_unique (hg : Trig d g) (hs : (∀ t, 0 ≤ g t) ∨ (∀ t, g t ≤ 0))
    (hn : ∃ t, g t ≠ 0) (hh : Trig e h) :
    ∀ x y, x ≠ 0 → y ≠ 0 → Fixed (abel h g) turn x → Fixed (abel h g) turn y → x = y := by
  refine unique_of_transform hh hg hg hs hn (fun z => z⁻¹ ^ 2 / 2) (fun z => z⁻¹) (-h)
    inv_injective (fun _ hz => continuousAt_inv₀ hz) ?_
  intro u t hu hne
  apply (((hu.inv hne).pow 2).div_const 2).congr_deriv
  simp only [abel, Pi.neg_apply, Pi.inv_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

/-- In either family the negative of the prescribed coefficient has the same
degree bound and gives the constant closed solution at one. -/
theorem attained (hg : Trig d g) :
    Trig d (-g) ∧ Fixed (abel g (-g)) turn 1 ∧ Fixed (abel (-g) g) turn 1 := by
  refine ⟨Profile.trig_neg hg, ⟨fun _ => 1, ?_, rfl, rfl⟩, ⟨fun _ => 1, ?_, rfl, rfl⟩⟩
  all_goals
    intro t _
    simpa [abel] using hasDerivAt_const t (1 : ℝ)

end Periodic.OneSign
