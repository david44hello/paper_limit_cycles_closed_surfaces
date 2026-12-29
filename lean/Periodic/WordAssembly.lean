-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
public import Periodic.Growth
public import Periodic.Profile
@[expose] public section
noncomputable section

open Real Filter

namespace Periodic.WordAssembly

/-- Realize a pair of words on the circle, prescribing the cubic coefficient for the
reciprocal kernel and the quadratic coefficient for the radical kernel. -/
def FiniteRealization : Prop :=
  ∀ (K : Kernel) (n m : ℕ) (F G : List Letter), 1 ≤ n → Words K n m F G →
    ∀ (e : ℕ) (g : ℝ → ℝ), Trig e g → BothSigns g →
    ∀ d : ℕ, 2 * max ((F.length + G.length) * m) e ≤ d →
      match K with
      | .reciprocal => WithCubic g d (2^n - 1)
      | .radical => WithQuadratic g d (2^n - 1)

/-- Charging for both words increases the logarithmic cost by at most `log 2`. -/
theorem log_total_le {a b m : ℕ} (h : 0 < (a + b) * m) :
    log (((a + b) * m : ℕ) : ℝ) ≤ log ((max a b * m : ℕ) : ℝ) + log 2 := by
  have hbound : (a + b) * m ≤ max a b * m * 2 := by
    calc
      _ ≤ 2 * max a b * m := Nat.mul_le_mul_right m (by omega)
      _ = _ := by ac_rfl
  have hmax : 0 < max a b * m := by omega
  calc
    _ ≤ log (((max a b * m : ℕ) : ℝ) * 2) :=
      log_le_log (by exact_mod_cast h) (by exact_mod_cast hbound)
    _ = _ := log_mul (by positivity) (by norm_num)

/-- For every index at least two, a unit increase in the cost constant absorbs `log 2`. -/
private theorem log_two_le {n : ℕ} (hn : 2 ≤ n) :
    log 2 ≤ (n : ℝ) / √(log n) := by
  have hn' : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n from hn)
  calc
    log 2 ≤ 2 - 1 := log_le_sub_one_of_pos (by norm_num)
    _ = 1 := by norm_num
    _ ≤ (n : ℝ) / √(log n) := by
      apply (one_le_div (sqrt_pos.mpr (log_pos hn'))).mpr
      exact (sqrt_le_sqrt (log_le_self (Nat.cast_nonneg n))).trans
        (sqrt_le_self_iff.mpr (Or.inr hn'.le))

/-- A common cost bound lets the same number of doublings serve both prescribed
coefficients, with the growth exponent chosen before the polynomial is fixed. -/
theorem trigLower (hLu : LuWords) (hreal : FiniteRealization) : TrigLower := by
  obtain ⟨C₁, hC₁, h₁⟩ := hLu .reciprocal
  obtain ⟨C₂, hC₂, h₂⟩ := hLu .radical
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((eventually_ge_atTop 2).and (h₁.and h₂))
  obtain ⟨c, hc, hbudget⟩ := budget (max C₁ C₂ + 1) (by positivity)
  refine ⟨c, hc, ?_⟩
  rintro g ⟨e, hg⟩ hsign
  filter_upwards [hbudget N e, eventually_ge_atTop e] with d hd he
  obtain ⟨n, hn, hgrowth, hdegree⟩ := hd
  obtain ⟨hn₂, ⟨m₁, F₁, G₁, hw₁, hcost₁⟩, m₂, F₂, G₂, hw₂, hcost₂⟩ := hN n hn
  have hcount : growth c d < ((2^n - 1 : ℕ) : ℝ) := by
    have hpow : 1 ≤ (2 : ℕ)^n := Nat.one_le_iff_ne_zero.mpr (by positivity)
    rw [Nat.cast_sub hpow]
    push_cast
    exact hgrowth
  -- The budget applies to the total cost of either pair of words.
  have fits {K : Kernel} {m : ℕ} {F G : List Letter} (hw : Words K n m F G)
      {C : ℝ} (hC : C ≤ max C₁ C₂)
      (hcost : log ((max F.length G.length * m : ℕ) : ℝ) ≤ C * n / √(log n)) :
      2 * max ((F.length + G.length) * m) e ≤ d := by
    have hpos : 0 < (F.length + G.length) * m :=
      Nat.mul_pos hw.2.1 (lt_of_lt_of_le (by decide) hw.1)
    apply hdegree _ hpos
    calc
      _ ≤ log ((max F.length G.length * m : ℕ) : ℝ) + log 2 := log_total_le hpos
      _ ≤ max C₁ C₂ * n / √(log n) + n / √(log n) :=
        add_le_add (hcost.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg n)) (sqrt_nonneg _))) (log_two_le hn₂)
      _ = _ := by rw [add_mul, one_mul, add_div]
  exact ⟨Profile.trig_mono hg he,
    ⟨_, hcount, hreal .reciprocal n m₁ F₁ G₁ (by omega) hw₁ e g hg hsign d
      (fits hw₁ (le_max_left _ _) hcost₁)⟩,
    ⟨_, hcount, hreal .radical n m₂ F₂ G₂ (by omega) hw₂ e g hg hsign d
      (fits hw₂ (le_max_right _ _) hcost₂)⟩⟩

end Periodic.WordAssembly
