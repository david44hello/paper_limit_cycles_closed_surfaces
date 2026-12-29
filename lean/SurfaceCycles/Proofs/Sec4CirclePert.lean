-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SurfaceCycles.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Monotone
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.Real.Irrational

/-!
# Section 4 circle dynamics: Diophantine density & rational circle perturbations

This module proves, completely from Lean's three standard axioms:
1. `isDiophantine_rat_add_sqrt_two` & `exists_diophantine_in_Ioo` & `dense_isDiophantine`:
   quadratic irrationals `(a + √2) / b` satisfy the Diophantine condition of order `β = 0`
   and are dense in `ℝ`.
2. `exists_reduced_rat_close`: every irrational `α` is arbitrarily well approximated by
   reduced rationals `p / q` with `q > Q`.
3. `circlePertFun` / `circlePertLift`: the explicit smooth perturbation
   `g(u) = u + p / q + b * sin (2 * π * q * M * u)` is a `C^∞` orientation-preserving circle
   diffeomorphism lift (`IsSmoothCircleDiffeoLift`), admits at least `M` distinct attracting
   and `M` distinct repelling hyperbolic periodic orbits of exact least section period `q`,
   and approximates `u ↦ u + α` arbitrarily closely in every `C^r` norm.
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff

namespace SurfaceCycles

/-! ## 1. Diophantine quadratic irrationals and density -/

/-- Every number `(a + √2) / b` (`a : ℤ`, `b : ℕ`, `0 < b`) is Diophantine of order `β = 0`. -/
theorem isDiophantine_rat_add_sqrt_two (a : ℤ) (b : ℕ) (hb : 0 < b) :
    IsDiophantine (((a : ℝ) + Real.sqrt 2) / (b : ℝ)) := by
  have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hsqrt2_irr : Irrational (Real.sqrt 2) := irrational_sqrt_two
  have hα_irr : Irrational (((a : ℝ) + Real.sqrt 2) / (b : ℝ)) := by
    have h1 : Irrational ((a : ℝ) + Real.sqrt 2) := hsqrt2_irr.intCast_add a
    have h2 : Irrational (((a : ℝ) + Real.sqrt 2) / ((b : ℤ) : ℝ)) :=
      h1.div_intCast (Int.natCast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hb))
    simpa using h2
  refine ⟨hα_irr, 1 / (4 * (b : ℝ)), by positivity, 0, le_rfl, fun p q hq => ?_⟩
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  rw [add_zero]
  set m : ℤ := (b : ℤ) * p - a * (q : ℤ)
  have hdiff : ((a : ℝ) + Real.sqrt 2) / (b : ℝ) - (p : ℝ) / (q : ℝ) =
      ((q : ℝ) * Real.sqrt 2 - (m : ℝ)) / ((b : ℝ) * (q : ℝ)) := by
    simp only [m]; push_cast; field_simp [ne_of_gt hbR, ne_of_gt hqR]; ring
  rw [hdiff, abs_div, abs_of_pos (mul_pos hbR hqR)]
  -- `2 * q² - m²` is a nonzero integer, hence `|2 * q² - m²| ≥ 1`:
  have hint_ne : (2 : ℤ) * ((q : ℤ) ^ 2) - m ^ 2 ≠ 0 := by
    intro h0
    have hreal : (2 : ℝ) * (q : ℝ) ^ 2 = (m : ℝ) ^ 2 := by
      have := congrArg (Int.cast (R := ℝ)) h0
      push_cast at this; linarith
    have hsq : ((q : ℝ) * Real.sqrt 2) ^ 2 = (m : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; linarith
    have habs : |(q : ℝ) * Real.sqrt 2| = |(m : ℝ)| := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h <;> simp [h]
    rw [abs_of_pos (mul_pos hqR (Real.sqrt_pos.mpr (by norm_num)))] at habs
    rcases abs_cases (m : ℝ) with ⟨hm1, _⟩ | ⟨hm2, _⟩
    · rw [hm1] at habs
      have hrat : Real.sqrt 2 = ((m : ℚ) / (q : ℚ) : ℝ) := by
        push_cast; exact (eq_div_iff (ne_of_gt hqR)).mpr (by linarith)
      exact hsqrt2_irr ⟨(m : ℚ) / (q : ℚ), by simpa using hrat.symm⟩
    · rw [hm2] at habs
      have hrat : Real.sqrt 2 = (((-m : ℤ) : ℚ) / (q : ℚ) : ℝ) := by
        push_cast; exact (eq_div_iff (ne_of_gt hqR)).mpr (by linarith)
      exact hsqrt2_irr ⟨((-m : ℤ) : ℚ) / (q : ℚ), by simpa using hrat.symm⟩
  have hge1 : (1 : ℝ) ≤ |(q : ℝ) * Real.sqrt 2 - (m : ℝ)| * |(q : ℝ) * Real.sqrt 2 + (m : ℝ)| := by
    rw [← abs_mul]
    have hprod : ((q : ℝ) * Real.sqrt 2 - (m : ℝ)) * ((q : ℝ) * Real.sqrt 2 + (m : ℝ)) =
        (((2 : ℤ) * ((q : ℤ) ^ 2) - m ^ 2 : ℤ) : ℝ) := by
      push_cast
      have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith
    rw [hprod]
    have h1 : (1 : ℤ) ≤ |(2 : ℤ) * ((q : ℤ) ^ 2) - m ^ 2| := Int.one_le_abs hint_ne
    exact_mod_cast h1
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  by_cases hsmall : |(q : ℝ) * Real.sqrt 2 - (m : ℝ)| ≤ 1
  · have hsum_le : |(q : ℝ) * Real.sqrt 2 + (m : ℝ)| ≤ 4 * (q : ℝ) := by
      have hrew : (q : ℝ) * Real.sqrt 2 + (m : ℝ) =
          2 * ((q : ℝ) * Real.sqrt 2) - ((q : ℝ) * Real.sqrt 2 - (m : ℝ)) := by ring
      rw [hrew]
      calc |2 * ((q : ℝ) * Real.sqrt 2) - ((q : ℝ) * Real.sqrt 2 - (m : ℝ))|
          ≤ |2 * ((q : ℝ) * Real.sqrt 2)| + |(q : ℝ) * Real.sqrt 2 - (m : ℝ)| := abs_sub _ _
        _ = 2 * (q : ℝ) * Real.sqrt 2 + |(q : ℝ) * Real.sqrt 2 - (m : ℝ)| := by
          rw [abs_of_pos (by positivity)]; ring
        _ ≤ 2 * (q : ℝ) * (3 / 2) + 1 := by nlinarith
        _ ≤ 4 * (q : ℝ) := by linarith
    have hsum_pos : 0 < |(q : ℝ) * Real.sqrt 2 + (m : ℝ)| := by
      by_contra h0; push Not at h0
      have h0' : |(q : ℝ) * Real.sqrt 2 + (m : ℝ)| = 0 := le_antisymm h0 (abs_nonneg _)
      rw [h0', mul_zero] at hge1; linarith
    have hlow : 1 / (4 * (q : ℝ)) ≤ |(q : ℝ) * Real.sqrt 2 - (m : ℝ)| := by
      rw [div_le_iff₀ (by positivity)]
      calc (1 : ℝ) ≤ |(q : ℝ) * Real.sqrt 2 - (m : ℝ)| * |(q : ℝ) * Real.sqrt 2 + (m : ℝ)| := hge1
        _ ≤ |(q : ℝ) * Real.sqrt 2 - (m : ℝ)| * (4 * (q : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
    calc 1 / (4 * (b : ℝ)) / (q : ℝ) ^ (2 : ℝ)
        = (1 / (4 * (q : ℝ))) / ((b : ℝ) * (q : ℝ)) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          field_simp [ne_of_gt hbR, ne_of_gt hqR]
      _ ≤ |(q : ℝ) * Real.sqrt 2 - (m : ℝ)| / ((b : ℝ) * (q : ℝ)) :=
          div_le_div_of_nonneg_right hlow (by positivity)
  · push Not at hsmall
    calc 1 / (4 * (b : ℝ)) / (q : ℝ) ^ (2 : ℝ)
        = (1 / (4 * (q : ℝ))) / ((b : ℝ) * (q : ℝ)) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          field_simp [ne_of_gt hbR, ne_of_gt hqR]
      _ ≤ 1 / ((b : ℝ) * (q : ℝ)) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          rw [div_le_one (by positivity)]; linarith
      _ ≤ |(q : ℝ) * Real.sqrt 2 - (m : ℝ)| / ((b : ℝ) * (q : ℝ)) :=
          div_le_div_of_nonneg_right (le_of_lt hsmall) (by positivity)

/-- Every nonempty open interval `(r₁, r₂)` contains a Diophantine number. -/
theorem exists_diophantine_in_Ioo {r₁ r₂ : ℝ} (h : r₁ < r₂) :
    ∃ α ∈ Ioo r₁ r₂, IsDiophantine α := by
  obtain ⟨b, hb⟩ := exists_nat_gt (1 / (r₂ - r₁))
  set B := b + 1
  have hB_pos : 0 < B := Nat.succ_pos b
  have hB_real : (0 : ℝ) < B := Nat.cast_pos.mpr hB_pos
  have hgap : (1 : ℝ) < (B : ℝ) * (r₂ - r₁) := by
    have h1 : 1 / (r₂ - r₁) < (B : ℝ) := lt_trans hb (by exact_mod_cast Nat.lt_succ_self b)
    rw [div_lt_iff₀ (sub_pos.mpr h)] at h1
    linarith
  set a : ℤ := ⌊(B : ℝ) * r₁ - Real.sqrt 2⌋ + 1
  refine ⟨((a : ℝ) + Real.sqrt 2) / (B : ℝ), ⟨?_, ?_⟩, isDiophantine_rat_add_sqrt_two a B hB_pos⟩
  · rw [lt_div_iff₀ hB_real]
    have hfl : (B : ℝ) * r₁ - Real.sqrt 2 < (a : ℝ) := by
      simp only [a]; push_cast; exact Int.lt_floor_add_one _
    linarith
  · rw [div_lt_iff₀ hB_real]
    have hfl : (a : ℝ) ≤ (B : ℝ) * r₁ - Real.sqrt 2 + 1 := by
      simp only [a]; push_cast; linarith [Int.floor_le ((B : ℝ) * r₁ - Real.sqrt 2)]
    linarith

/-- The set of Diophantine numbers is dense in `ℝ`. -/
theorem dense_isDiophantine : Dense {α : ℝ | IsDiophantine α} := by
  rw [Metric.dense_iff]
  intro x ε hε
  obtain ⟨α, hα_mem, hα_dio⟩ := exists_diophantine_in_Ioo (show x - ε < x + ε by linarith)
  refine ⟨α, ?_, hα_dio⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hα_mem.1, hα_mem.2]

/-! ## 2. Approximation of irrationals by reduced rationals with large denominator -/

/-- Every irrational `α` can be approximated within `ε > 0` by a reduced rational `p / q`
with `q > Q`. -/
theorem exists_reduced_rat_close {α : ℝ} (hα : Irrational α) (Q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (p : ℤ) (q : ℕ), Q < q ∧ Nat.Coprime p.natAbs q ∧ |α - (p : ℝ) / (q : ℝ)| < ε := by
  -- Choose a prime `q > max Q ⌈1 / ε⌉₊`! Wait: `p = ⌊q * α⌋` might be divisible by `q`!
  -- Better: choose `p = ⌊q * α⌋` or `p = ⌊q * α⌋ + 1`: at least ONE of two consecutive integers
  -- is NOT divisible by a prime `q ≥ 2`, hence coprime to `q`, and BOTH are within `1/q < ε` of `α`!
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (max (Q + 1) (max (N + 1) 2))
  have hQ_lt : Q < q := lt_of_lt_of_le (Nat.lt_succ_self Q) (le_trans (le_max_left _ _) hq_ge)
  have hN_lt : N < q :=
    lt_of_lt_of_le (Nat.lt_succ_self N) (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hq_ge)
  have hq_pos : 0 < q := hq_prime.pos
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
  have hinv_lt : 1 / (q : ℝ) < ε := by
    rw [div_lt_iff₀ hqR]
    have h1 : 1 / ε < (q : ℝ) := lt_trans hN (by exact_mod_cast hN_lt)
    rwa [div_lt_iff₀ hε, mul_comm] at h1
  set k : ℤ := ⌊(q : ℝ) * α⌋
  have hk_le : (k : ℝ) ≤ (q : ℝ) * α := Int.floor_le _
  have hk_lt : (q : ℝ) * α < (k : ℝ) + 1 := Int.lt_floor_add_one _
  -- At least one of `k` and `k + 1` is not divisible by `q`:
  by_cases hdiv : q ∣ k.natAbs
  · -- Then `q` does not divide `(k + 1).natAbs`!
    have hnotdiv : ¬ q ∣ (k + 1).natAbs := by
      intro hdiv2
      have h1 : (q : ℤ) ∣ k := Int.natCast_dvd.mpr hdiv
      have h2 : (q : ℤ) ∣ k + 1 := Int.natCast_dvd.mpr hdiv2
      have h3 : (q : ℤ) ∣ (k + 1) - k := dvd_sub h2 h1
      rw [add_sub_cancel_left] at h3
      have hq1 : q = 1 := by
        exact_mod_cast Int.eq_one_of_dvd_one (Nat.cast_nonneg q) h3
      exact hq_prime.ne_one hq1
    have hcop : Nat.Coprime (k + 1).natAbs q :=
      (hq_prime.coprime_iff_not_dvd.mpr hnotdiv).symm
    refine ⟨k + 1, q, hQ_lt, hcop, ?_⟩
    rw [abs_lt]
    have hdiv1 : ((k + 1 : ℤ) : ℝ) / (q : ℝ) - α < 1 / (q : ℝ) := by
      push_cast
      have h1 : (k : ℝ) / (q : ℝ) ≤ α := (div_le_iff₀ hqR).mpr (by linarith)
      have h1_ne : (k : ℝ) / (q : ℝ) ≠ α := fun h =>
        hα ⟨(k : ℚ) / (q : ℚ), by simpa using h⟩
      have h1_lt : (k : ℝ) / (q : ℝ) < α := lt_of_le_of_ne h1 h1_ne
      have h2 : ((k : ℝ) + 1) / (q : ℝ) = (k : ℝ) / (q : ℝ) + 1 / (q : ℝ) := by ring
      linarith
    have hdiv2 : α - ((k + 1 : ℤ) : ℝ) / (q : ℝ) < 0 := by
      push_cast; rw [sub_neg, lt_div_iff₀ hqR]; linarith
    constructor <;> linarith
  · have hcop : Nat.Coprime k.natAbs q :=
      (hq_prime.coprime_iff_not_dvd.mpr hdiv).symm
    refine ⟨k, q, hQ_lt, hcop, ?_⟩
    rw [abs_lt]
    have hdiv1 : α - (k : ℝ) / (q : ℝ) < 1 / (q : ℝ) := by
      rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hqR]; linarith
    have hdiv2 : 0 ≤ α - (k : ℝ) / (q : ℝ) := by
      rw [sub_nonneg, div_le_iff₀ hqR]; linarith
    constructor <;> linarith

/-! ## 3. Rational circle perturbation `u ↦ u + p/q + b sin(2π q M u)` -/

/-- Explicit smooth circle perturbation lift `g(u) = u + p/q + b * sin (2π q M u)` (§4). -/
noncomputable def circlePertFun (p : ℤ) (q M : ℕ) (b : ℝ) (u : ℝ) : ℝ :=
  u + (p : ℝ) / (q : ℝ) + b * Real.sin (2 * Real.pi * (q : ℝ) * (M : ℝ) * u)

theorem circlePertFun_smooth (p : ℤ) (q M : ℕ) (b : ℝ) :
    ContDiff ℝ ∞ (circlePertFun p q M b) := by
  unfold circlePertFun
  exact (contDiff_id.add contDiff_const).add
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))

theorem circlePertFun_add_one (p : ℤ) (q M : ℕ) (b u : ℝ) :
    circlePertFun p q M b (u + 1) = circlePertFun p q M b u + 1 := by
  unfold circlePertFun
  have hsin : Real.sin (2 * Real.pi * (q : ℝ) * (M : ℝ) * (u + 1)) =
      Real.sin (2 * Real.pi * (q : ℝ) * (M : ℝ) * u) := by
    have harg : 2 * Real.pi * (q : ℝ) * (M : ℝ) * (u + 1) =
        2 * Real.pi * (q : ℝ) * (M : ℝ) * u + ((q * M : ℕ) : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    rw [harg, Real.sin_add_nat_mul_two_pi]
  rw [hsin]; ring

theorem circlePertFun_hasDerivAt (p : ℤ) (q M : ℕ) (b u : ℝ) :
    HasDerivAt (circlePertFun p q M b)
      (1 + 2 * Real.pi * (q : ℝ) * (M : ℝ) * b *
        Real.cos (2 * Real.pi * (q : ℝ) * (M : ℝ) * u)) u := by
  unfold circlePertFun
  have h1 : HasDerivAt (fun x : ℝ => x + (p : ℝ) / (q : ℝ)) 1 u :=
    (hasDerivAt_id u).add_const _
  have h2 : HasDerivAt (fun x : ℝ => 2 * Real.pi * (q : ℝ) * (M : ℝ) * x)
      (2 * Real.pi * (q : ℝ) * (M : ℝ)) u := by
    simpa using (hasDerivAt_id u).const_mul (2 * Real.pi * (q : ℝ) * (M : ℝ))
  have h3 : HasDerivAt (fun x : ℝ => b * Real.sin (2 * Real.pi * (q : ℝ) * (M : ℝ) * x))
      (b * (Real.cos (2 * Real.pi * (q : ℝ) * (M : ℝ) * u) *
        (2 * Real.pi * (q : ℝ) * (M : ℝ)))) u :=
    (Real.hasDerivAt_sin _ |>.comp u h2).const_mul b
  convert h1.add h3 using 1
  ring

theorem circlePertFun_deriv_pos (p : ℤ) (q M : ℕ) (b : ℝ)
    (hb0 : 0 < b) (hb1 : 2 * Real.pi * (q : ℝ) * (M : ℝ) * b < 1) (u : ℝ) :
    0 < deriv (circlePertFun p q M b) u := by
  rw [(circlePertFun_hasDerivAt p q M b u).deriv]
  have hcos : -1 ≤ Real.cos (2 * Real.pi * (q : ℝ) * (M : ℝ) * u) := Real.neg_one_le_cos _
  have hnn : 0 ≤ 2 * Real.pi * (q : ℝ) * (M : ℝ) * b := by positivity
  nlinarith

theorem circlePertFun_isSmoothDiffeo (p : ℤ) (q M : ℕ) (b : ℝ)
    (hb0 : 0 < b) (hb1 : 2 * Real.pi * (q : ℝ) * (M : ℝ) * b < 1) :
    IsSmoothCircleDiffeoLift (circlePertFun p q M b) :=
  ⟨circlePertFun_smooth p q M b, circlePertFun_add_one p q M b,
    circlePertFun_deriv_pos p q M b hb0 hb1⟩

/-- Package `circlePertFun` as a Mathlib `CircleDeg1Lift`. -/
noncomputable def circlePertLift (p : ℤ) (q M : ℕ) (b : ℝ)
    (hb0 : 0 < b) (hb1 : 2 * Real.pi * (q : ℝ) * (M : ℝ) * b < 1) : CircleDeg1Lift where
  toFun := circlePertFun p q M b
  monotone' := by
    intro x y hxy
    unfold circlePertFun
    have hsin : |Real.sin (2 * Real.pi * (q : ℝ) * (M : ℝ) * y) -
        Real.sin (2 * Real.pi * (q : ℝ) * (M : ℝ) * x)| ≤
        |2 * Real.pi * (q : ℝ) * (M : ℝ) * y - 2 * Real.pi * (q : ℝ) * (M : ℝ) * x| := by
      rw [Real.sin_sub_sin, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have h1 : |Real.sin ((2 * Real.pi * (q : ℝ) * (M : ℝ) * y - 2 * Real.pi * (q : ℝ) * (M : ℝ) * x) / 2)| ≤
          |(2 * Real.pi * (q : ℝ) * (M : ℝ) * y - 2 * Real.pi * (q : ℝ) * (M : ℝ) * x) / 2| :=
        Real.abs_sin_le_abs
      have h2 : |Real.cos ((2 * Real.pi * (q : ℝ) * (M : ℝ) * y + 2 * Real.pi * (q : ℝ) * (M : ℝ) * x) / 2)| ≤ 1 :=
        Real.abs_cos_le_one _
      have h3 : 2 * |(2 * Real.pi * (q : ℝ) * (M : ℝ) * y - 2 * Real.pi * (q : ℝ) * (M : ℝ) * x) / 2| =
          |2 * Real.pi * (q : ℝ) * (M : ℝ) * y - 2 * Real.pi * (q : ℝ) * (M : ℝ) * x| := by
        rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; ring
      nlinarith [abs_nonneg (Real.sin ((2 * Real.pi * (q : ℝ) * (M : ℝ) * y - 2 * Real.pi * (q : ℝ) * (M : ℝ) * x) / 2))]
    have hrew : 2 * Real.pi * (q : ℝ) * (M : ℝ) * y - 2 * Real.pi * (q : ℝ) * (M : ℝ) * x =
        (2 * Real.pi * (q : ℝ) * (M : ℝ)) * (y - x) := by ring
    rw [hrew, abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hxy))] at hsin
    have hmul : b * |Real.sin (2 * Real.pi * (q : ℝ) * (M : ℝ) * y) -
        Real.sin (2 * Real.pi * (q : ℝ) * (M : ℝ) * x)| ≤
        (2 * Real.pi * (q : ℝ) * (M : ℝ) * b) * (y - x) := by
      have := mul_le_mul_of_nonneg_left hsin (le_of_lt hb0)
      linarith
    have hsub : -(b * |Real.sin (2 * Real.pi * (q : ℝ) * (M : ℝ) * y) -
        Real.sin (2 * Real.pi * (q : ℝ) * (M : ℝ) * x)|) ≤
        b * (Real.sin (2 * Real.pi * (q : ℝ) * (M : ℝ) * y) -
          Real.sin (2 * Real.pi * (q : ℝ) * (M : ℝ) * x)) := by
      have := neg_abs_le (Real.sin (2 * Real.pi * (q : ℝ) * (M : ℝ) * y) -
        Real.sin (2 * Real.pi * (q : ℝ) * (M : ℝ) * x))
      nlinarith
    nlinarith [sub_nonneg.mpr hxy]
  map_add_one' := circlePertFun_add_one p q M b

@[simp]
lemma coe_circlePertLift (p : ℤ) (q M : ℕ) (b : ℝ)
    (hb0 : 0 < b) (hb1 : 2 * Real.pi * (q : ℝ) * (M : ℝ) * b < 1) :
    ⇑(circlePertLift p q M b hb0 hb1) = circlePertFun p q M b := rfl

/-- Exact orbit count for the rational circle perturbation (§4):
`circlePertLift p q M b` has at least `M` distinct attracting and `M` distinct repelling
hyperbolic periodic orbits of exact least section period `q`. -/
theorem circlePertLift_hyperbolic_orbits (p : ℤ) (q M : ℕ)
    (hq : 0 < q) (hcop : Nat.Coprime p.natAbs q) (hM : 0 < M)
    (b : ℝ) (hb0 : 0 < b) (hb1 : 2 * Real.pi * (q : ℝ) * (M : ℝ) * b < 1) :
    let P := circlePertLift p q M b hb0 hb1
    (∃ attr : Fin M → ℝ,
      (∀ i, HasLeastSectionPeriod P q (attr i)) ∧
      (∀ i, 0 < deriv (P^[q]) (attr i) ∧ deriv (P^[q]) (attr i) < 1) ∧
      (∀ i j, i ≠ j → ¬ SameCircleOrbit P (attr i) (attr j))) ∧
    (∃ repel : Fin M → ℝ,
      (∀ i, HasLeastSectionPeriod P q (repel i)) ∧
      (∀ i, 1 < deriv (P^[q]) (repel i)) ∧
      (∀ i j, i ≠ j → ¬ SameCircleOrbit P (repel i) (repel j))) := by
  intro P
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have h2qM_ne : (2 * (q : ℝ) * (M : ℝ)) ≠ 0 := by positivity
  -- At any `u_k = k / (2 * q * M)`, every iterate `P^[j] u_k = u_k + j * (p / q)`!
  let uPt : ℕ → ℝ := fun k => (k : ℝ) / (2 * (q : ℝ) * (M : ℝ))
  have hiter : ∀ (k j : ℕ), P^[j] (uPt k) = uPt k + (j : ℝ) * ((p : ℝ) / (q : ℝ)) := by
    intro k j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih]
      change circlePertFun p q M b (uPt k + (j : ℝ) * ((p : ℝ) / (q : ℝ))) = _
      unfold circlePertFun
      have harg : 2 * Real.pi * (q : ℝ) * (M : ℝ) * (uPt k + (j : ℝ) * ((p : ℝ) / (q : ℝ))) =
          (((k : ℤ) + 2 * (j : ℤ) * p * (M : ℤ) : ℤ) : ℝ) * Real.pi := by
        dsimp only [uPt]; push_cast; field_simp [ne_of_gt hqR, ne_of_gt hMR]
      rw [harg, Real.sin_int_mul_pi, mul_zero, add_zero]
      push_cast; ring
  -- Chain rule for `deriv (P^[j]) (uPt k)`:
  have hderiv_iter : ∀ (k j : ℕ),
      HasDerivAt (P^[j])
        ((1 + (-1 : ℝ) ^ k * (2 * Real.pi * (q : ℝ) * (M : ℝ) * b)) ^ j) (uPt k) := by
    intro k j
    induction j with
    | zero =>
      simpa using hasDerivAt_id (uPt k)
    | succ j ih =>
      rw [Function.iterate_succ']
      have hd_step : HasDerivAt P
          (1 + (-1 : ℝ) ^ k * (2 * Real.pi * (q : ℝ) * (M : ℝ) * b)) (P^[j] (uPt k)) := by
        rw [hiter k j]
        have harg : 2 * Real.pi * (q : ℝ) * (M : ℝ) * (uPt k + (j : ℝ) * ((p : ℝ) / (q : ℝ))) =
            (k : ℝ) * Real.pi + ((j : ℤ) * p * (M : ℤ) : ℤ) * (2 * Real.pi) := by
          dsimp only [uPt]; push_cast; field_simp [ne_of_gt hqR, ne_of_gt hMR]
        have hcos : Real.cos (2 * Real.pi * (q : ℝ) * (M : ℝ) * (uPt k + (j : ℝ) * ((p : ℝ) / (q : ℝ)))) =
            (-1 : ℝ) ^ k := by
          rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_nat_mul_pi]
        have hbase := circlePertFun_hasDerivAt p q M b (uPt k + (j : ℝ) * ((p : ℝ) / (q : ℝ)))
        rw [hcos] at hbase
        have heq_mul : 1 + (-1 : ℝ) ^ k * (2 * Real.pi * (q : ℝ) * (M : ℝ) * b) =
            1 + 2 * Real.pi * (q : ℝ) * (M : ℝ) * b * (-1 : ℝ) ^ k := by ring
        rw [heq_mul]
        exact hbase
      have hcomp := hd_step.comp (uPt k) ih
      convert hcomp using 1
      rw [pow_succ']
  -- Exact least section period `q` for every `uPt k`:
  have hleast : ∀ k : ℕ, HasLeastSectionPeriod P q (uPt k) := by
    intro k
    refine ⟨hq, ⟨p, ?_⟩, ?_⟩
    · rw [hiter k q]; field_simp [ne_of_gt hqR]
    · intro j hj0 hjq m hm
      rw [hiter k j] at hm
      have hjp : (j : ℝ) * ((p : ℝ) / (q : ℝ)) = (m : ℝ) := by linarith
      have hint : (j : ℤ) * p = (m : ℤ) * (q : ℤ) := by
        have hmul_q : (j : ℝ) * (p : ℝ) = (m : ℝ) * (q : ℝ) := by
          have h1 : ((j : ℝ) * (p : ℝ)) / (q : ℝ) = (m : ℝ) := by rw [mul_div_assoc]; exact hjp
          exact (div_eq_iff (ne_of_gt hqR)).mp h1
        exact_mod_cast hmul_q
      have hqdvd : q ∣ (j * p.natAbs) := by
        have h1 : (q : ℤ) ∣ (j : ℤ) * p := ⟨m, by linarith⟩
        have h2 : q ∣ ((j : ℤ) * p).natAbs := Int.natCast_dvd.mp h1
        simpa [Int.natAbs_mul] using h2
      have hqdvd_j : q ∣ j := hcop.symm.dvd_of_dvd_mul_right hqdvd
      exact absurd (Nat.le_of_dvd hj0 hqdvd_j) (not_le_of_gt hjq)
  -- Distinctness of orbits among even indices `2i` (and among odd indices `2i + 1`) for `i < M`:
  have hdisj_same_parity : ∀ (r : ℕ) (i₁ i₂ : Fin M), i₁ ≠ i₂ →
      ¬ SameCircleOrbit P (uPt (2 * i₁.1 + r)) (uPt (2 * i₂.1 + r)) := by
    intro r i₁ i₂ hne ⟨j, m, hm⟩
    rw [hiter] at hm
    have hrat : ((i₁.1 : ℝ) - (i₂.1 : ℝ)) / (M : ℝ) = ((m * (q : ℤ) - (j : ℤ) * p : ℤ) : ℝ) := by
      have h1 := congrArg (fun x => x * (q : ℝ)) hm
      dsimp only [uPt] at h1
      push_cast at h1 ⊢
      field_simp [ne_of_gt hqR, ne_of_gt hMR] at h1 ⊢
      linarith
    set d : ℤ := m * (q : ℤ) - (j : ℤ) * p
    have hd_eq : (i₁.1 : ℤ) - (i₂.1 : ℤ) = d * (M : ℤ) := by
      have : (i₁.1 : ℝ) - (i₂.1 : ℝ) = (d : ℝ) * (M : ℝ) := (div_eq_iff (ne_of_gt hMR)).mp hrat
      exact_mod_cast this
    have hM_dvd : (M : ℤ) ∣ ((i₁.1 : ℤ) - (i₂.1 : ℤ)) := ⟨d, by linarith⟩
    have hM_dvd_nat : M ∣ ((i₁.1 : ℤ) - (i₂.1 : ℤ)).natAbs := Int.natCast_dvd.mp hM_dvd
    have hzero : ((i₁.1 : ℤ) - (i₂.1 : ℤ)).natAbs = 0 := by
      by_contra hnz
      have hge : M ≤ ((i₁.1 : ℤ) - (i₂.1 : ℤ)).natAbs := Nat.le_of_dvd (Nat.pos_of_ne_zero hnz) hM_dvd_nat
      omega
    exact hne (Fin.ext (by omega))
  -- Construct `attr i = uPt (2 * i + 1)` and `repel i = uPt (2 * i)`:
  have hωb_pos : 0 < 2 * Real.pi * (q : ℝ) * (M : ℝ) * b := by positivity
  refine ⟨⟨fun i => uPt (2 * i.1 + 1), fun i => hleast _, fun i => ?_,
      fun i j hij => hdisj_same_parity 1 i j hij⟩,
    ⟨fun i => uPt (2 * i.1), fun i => hleast _, fun i => ?_,
      fun i j hij => hdisj_same_parity 0 i j hij⟩⟩
  · rw [(hderiv_iter (2 * i.1 + 1) q).deriv]
    have hpow : (-1 : ℝ) ^ (2 * i.1 + 1) = -1 := by simp [pow_add, pow_mul]
    rw [hpow, neg_one_mul, ← sub_eq_add_neg]
    have h0 : 0 < 1 - 2 * Real.pi * (q : ℝ) * (M : ℝ) * b := by linarith
    have h1 : 1 - 2 * Real.pi * (q : ℝ) * (M : ℝ) * b < 1 := by linarith
    exact ⟨pow_pos h0 q, pow_lt_one₀ (le_of_lt h0) h1 (Nat.pos_iff_ne_zero.mp hq)⟩
  · rw [(hderiv_iter (2 * i.1) q).deriv]
    have hpow : (-1 : ℝ) ^ (2 * i.1) = 1 := by simp [pow_mul]
    rw [hpow, one_mul]
    exact one_lt_pow₀ (by linarith) (Nat.pos_iff_ne_zero.mp hq)

/-! ## 4. `C^r` closeness of `circlePertFun` to rigid rotation `u ↦ u + α` -/

lemma iteratedDeriv_sin_mul (freq : ℝ) : ∀ (k : ℕ) (u : ℝ),
    ‖iteratedDeriv k (fun v => Real.sin (freq * v)) u‖ ≤ |freq| ^ k := by
  -- Prove simultaneously for `sin (freq * v)` and `cos (freq * v)` by induction on `k`:
  suffices h : ∀ (k : ℕ) (u : ℝ),
      ‖iteratedDeriv k (fun v => Real.sin (freq * v)) u‖ ≤ |freq| ^ k ∧
      ‖iteratedDeriv k (fun v => Real.cos (freq * v)) u‖ ≤ |freq| ^ k by
    exact fun k u => (h k u).1
  intro k
  induction k with
  | zero =>
    intro u
    simp [Real.abs_sin_le_one, Real.abs_cos_le_one]
  | succ k ih =>
    intro u
    have hdsin : deriv (fun v => Real.sin (freq * v)) = fun v => freq * Real.cos (freq * v) := by
      funext v
      have h : HasDerivAt (fun x => Real.sin (freq * x)) (Real.cos (freq * v) * freq) v :=
        (Real.hasDerivAt_sin (freq * v)).comp v (by simpa using (hasDerivAt_id v).const_mul freq)
      rw [h.deriv]; ring
    have hdcos : deriv (fun v => Real.cos (freq * v)) = fun v => (-freq) * Real.sin (freq * v) := by
      funext v
      have h : HasDerivAt (fun x => Real.cos (freq * x)) (-Real.sin (freq * v) * freq) v :=
        (Real.hasDerivAt_cos (freq * v)).comp v (by simpa using (hasDerivAt_id v).const_mul freq)
      rw [h.deriv]; ring
    rw [iteratedDeriv_succ', hdsin, iteratedDeriv_succ', hdcos,
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
    constructor
    · rw [norm_mul, Real.norm_eq_abs, pow_succ']
      exact mul_le_mul_of_nonneg_left (ih u).2 (abs_nonneg freq)
    · rw [norm_mul, Real.norm_eq_abs, abs_neg, pow_succ']
      exact mul_le_mul_of_nonneg_left (ih u).1 (abs_nonneg freq)

theorem circlePertFun_iteratedDeriv_close (α : ℝ) (p : ℤ) (q M : ℕ) (b : ℝ)
    (hb : 0 < b) :
    (∀ u, |circlePertFun p q M b u - (u + α)| ≤ |(p : ℝ) / (q : ℝ) - α| + b) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ u,
      ‖iteratedDeriv k (fun v => circlePertFun p q M b v - (v + α)) u‖ ≤
        b * (2 * Real.pi * (q : ℝ) * (M : ℝ)) ^ k) := by
  have hfun : (fun v => circlePertFun p q M b v - (v + α)) =
      fun v => ((p : ℝ) / (q : ℝ) - α) + b * Real.sin (2 * Real.pi * (q : ℝ) * (M : ℝ) * v) := by
    funext v; unfold circlePertFun; ring
  constructor
  · intro u
    rw [congrFun hfun u]
    calc |(p : ℝ) / (q : ℝ) - α + b * Real.sin (2 * Real.pi * (q : ℝ) * (M : ℝ) * u)|
        ≤ |(p : ℝ) / (q : ℝ) - α| + |b * Real.sin (2 * Real.pi * (q : ℝ) * (M : ℝ) * u)| :=
          abs_add_le _ _
      _ = |(p : ℝ) / (q : ℝ) - α| + b * |Real.sin (2 * Real.pi * (q : ℝ) * (M : ℝ) * u)| := by
          rw [abs_mul, abs_of_pos hb]
      _ ≤ |(p : ℝ) / (q : ℝ) - α| + b * 1 := by
          gcongr; exact Real.abs_sin_le_one _
      _ = |(p : ℝ) / (q : ℝ) - α| + b := by ring
  · intro k hk u
    rw [hfun]
    cases k with
    | zero => omega
    | succ m =>
      have hderiv : deriv (fun v => ((p : ℝ) / (q : ℝ) - α) +
          b * Real.sin (2 * Real.pi * (q : ℝ) * (M : ℝ) * v)) =
          deriv (fun v => b * Real.sin (2 * Real.pi * (q : ℝ) * (M : ℝ) * v)) := by
        funext v
        exact deriv_const_add _
      rw [iteratedDeriv_succ', hderiv, ← iteratedDeriv_succ', iteratedDeriv_const_mul_field,
        norm_mul, Real.norm_eq_abs, abs_of_pos hb]
      have hω_nn : 0 ≤ 2 * Real.pi * (q : ℝ) * (M : ℝ) := by positivity
      calc b * ‖iteratedDeriv (m + 1) (fun v => Real.sin (2 * Real.pi * (q : ℝ) * (M : ℝ) * v)) u‖
          ≤ b * |2 * Real.pi * (q : ℝ) * (M : ℝ)| ^ (m + 1) :=
            mul_le_mul_of_nonneg_left (iteratedDeriv_sin_mul _ (m + 1) u) (le_of_lt hb)
        _ = b * (2 * Real.pi * (q : ℝ) * (M : ℝ)) ^ (m + 1) := by rw [abs_of_nonneg hω_nn]

end SurfaceCycles
