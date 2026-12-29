-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
@[expose] public section
noncomputable section

open Real Filter

namespace Periodic

private theorem eventually_log_bounds (A B : ℝ) :
    ∀ᶠ d : ℕ in atTop, A ≤ log d ∧ B ≤ √(log (log d)) := by
  have h : Tendsto (fun d : ℕ => log d) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact (h.eventually_ge_atTop A).and
    ((tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp h)).eventually_ge_atTop B)

/-- Since the growth bound is at least one, a factor of `1 + b` covers a loss of `b`. -/
private theorem growth_add_lt {c b y : ℝ} {d : ℕ} (hc : 0 < c) (hd : 1 ≤ d)
    (hb : 0 ≤ b) (hy : 0 < y)
    (h : log (1 + b) + c * √(log (log d)) * log d < log y) :
    growth c d + b < y := by
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hg : 1 ≤ growth c d := one_le_rpow hd' (by positivity)
  have hg' : 0 < growth c d := lt_of_lt_of_le zero_lt_one hg
  calc
    growth c d + b ≤ (1 + b) * growth c d := by
      rw [add_mul, one_mul]
      exact add_le_add_right (le_mul_of_one_le_right hb hg) _
    _ < y := by
      apply (log_lt_log_iff (by positivity) hy).mp
      rw [log_mul (by positivity) hg'.ne', growth, log_rpow (by positivity)]
      exact h

/-- Choose the number of doublings so that even after losing one solution the count
exceeds the growth bound, while the two contributions to the degree fit below `d`. -/
theorem budget (C : ℝ) (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧ ∀ N G : ℕ, ∀ᶠ d : ℕ in atTop, ∃ n : ℕ, N ≤ n ∧
      growth c d < (2 : ℝ)^n - 1 ∧
      ∀ q : ℕ, 0 < q → log q ≤ C * n / √(log n) → 2 * max q G ≤ d := by
  let k := 1 / (2 * C)
  have hk : 0 < k := by unfold k; positivity
  have hCk : C * k = 1 / 2 := by unfold k; field_simp
  have htwo : 0 < log 2 := log_pos (by norm_num)
  refine ⟨log 2 / 2 * k, by positivity, ?_⟩
  intro N G
  filter_upwards [eventually_log_bounds (max 3 N) (2 / k), eventually_ge_atTop (2 * G),
    eventually_ge_atTop 1] with d hlogs hG hd
  obtain ⟨hlarge, hs⟩ := hlogs
  obtain ⟨hthree, hN⟩ := max_le_iff.mp hlarge
  have hlog : 0 < log d := by linarith
  let x := k * √(log (log d)) * log d
  let n := ⌊x⌋₊
  have hfloor : (n : ℝ) ≤ x := Nat.floor_le (by unfold x; positivity)
  have hround : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  -- The unrounded choice is at least twice log d, so the floor is still at least log d.
  have hn : log d ≤ (n : ℝ) := by
    have hx : 2 * log d ≤ x :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀' hk).mp hs) hlog.le
    linarith only [hx, hround, hthree]
  refine ⟨n, by exact_mod_cast hN.trans hn, ?_, ?_⟩
  · apply lt_sub_iff_add_lt.mpr
    apply growth_add_lt (by positivity) hd (by norm_num) (by positivity)
    rw [show (1 : ℝ) + 1 = 2 by norm_num, log_pow]
    calc
      _ = (1 + x / 2) * log 2 := by unfold x; ring
      _ < (n : ℝ) * log 2 :=
        mul_lt_mul_of_pos_right (by linarith only [hround, hn, hthree]) htwo
  · intro q hq hcost
    -- The denominator in the cost estimate cancels the square root in the choice of n.
    have hsqrt : √(log (log d)) ≤ √(log n) := sqrt_le_sqrt (log_le_log hlog hn)
    have hpos : 0 < √(log n) := lt_of_lt_of_le (lt_of_lt_of_le (by positivity) hs) hsqrt
    have hqlog : log q ≤ log d / 2 := by
      refine hcost.trans ((div_le_iff₀ hpos).mpr ?_)
      calc
        C * n ≤ C * x := mul_le_mul_of_nonneg_left hfloor hC.le
        _ = log d / 2 * √(log (log d)) := by
          unfold x
          rw [← mul_assoc, ← mul_assoc, hCk]
          ring
        _ ≤ log d / 2 * √(log n) := mul_le_mul_of_nonneg_left hsqrt (by positivity)
    have hqd : 2 * (q : ℝ) ≤ d := by
      apply (log_le_log_iff (by positivity) (by positivity)).mp
      rw [log_mul (by norm_num) (by positivity)]
      linarith only [hqlog, hthree, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have : 2 * q ≤ d := by exact_mod_cast hqd
    omega

/-- A linear change of degree and a loss of two in the count can be absorbed
by reducing the constant in the exponent. -/
theorem rescale (a : ℝ) (ha : 0 < a) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∀ᶠ D : ℕ in atTop, ∃ d : ℕ,
      N ≤ d ∧ 3 * d + 19 ≤ D ∧ growth c D + 2 < growth a d := by
  refine ⟨a / 8, by positivity, ?_⟩
  intro N
  have hdiv : Tendsto (fun D : ℕ => D / 4) atTop atTop :=
    tendsto_atTop_atTop.mpr fun n => ⟨4 * n, fun D hD => by omega⟩
  filter_upwards [eventually_ge_atTop 76, hdiv.eventually_ge_atTop N,
    hdiv.eventually (eventually_log_bounds 3 (2 / a))] with D hD hN hlogs
  let d := D / 4
  refine ⟨d, hN, by unfold d; omega, ?_⟩
  have hd : 5 ≤ d := by unfold d; omega
  obtain ⟨hthree, hs⟩ : 3 ≤ log d ∧ 2 / a ≤ √(log (log d)) := hlogs
  have hlog : 0 < log d := by linarith
  -- Both logarithms increase by at most a factor of two when passing from d to D.
  have hsq : D ≤ d ^ 2 := by
    have hlin : D ≤ 4 * d + 3 := by unfold d; omega
    nlinarith [Nat.mul_le_mul_right d hd]
  have hlogD : log D ≤ 2 * log d := by
    have h : (D : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast hsq
    simpa only [log_pow, Nat.cast_ofNat] using log_le_log (by positivity) h
  have hloglog : log (log D) ≤ 2 * log (log d) := by
    have h : log D ≤ (log d) ^ 2 := hlogD.trans (by nlinarith)
    have hpos : 0 < log D := log_pos (by exact_mod_cast (by omega : 1 < D))
    simpa only [log_pow, Nat.cast_ofNat] using log_le_log hpos h
  have hsqrt : √(log (log D)) ≤ 2 * √(log (log d)) := by
    have hnonneg : 0 ≤ log (log d) := log_nonneg (by linarith)
    apply (sqrt_le_left (by positivity)).mpr
    rw [mul_pow, sq_sqrt hnonneg]
    linarith
  -- Half of the exponent suffices for the comparison, leaving a factor greater than three.
  have hga : 0 < growth a d := rpow_pos_of_pos (by positivity) _
  apply growth_add_lt (by positivity) (by omega) (by norm_num) hga
  rw [show (1 : ℝ) + 2 = 3 by norm_num, growth, log_rpow (by positivity)]
  have hmargin : log 3 < a * √(log (log d)) * log d / 2 := by
    have h := mul_le_mul_of_nonneg_right ((div_le_iff₀' ha).mp hs) hlog.le
    linarith only [hthree, h, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  calc
    _ ≤ log 3 + a / 8 * (2 * √(log (log d))) * (2 * log d) := by gcongr
    _ < a * √(log (log d)) * log d := by linarith only [hmargin]

end Periodic
