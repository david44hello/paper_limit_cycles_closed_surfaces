-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SurfaceCycles.Defs
public import Mathlib.Analysis.Analytic.Composition
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 2.1 analytic & Fourier core for the Klein bottle family

This module proves, completely from Lean's three standard axioms:
1. Strictly increasing odd prime sequence `kleinPrime j > j + 1`, `kleinM j = (j + 1) * kleinPrime j ≥ 3`,
   and `kleinB j = exp (-(kleinM j)^2)`.
2. The real analytic, odd, `2π`-periodic function `kleinF x = ∑' j, kleinB j * sin (kleinM j * x)`
   and its derivative bounds, and the real analytic, even, `2π`-periodic Poisson kernel
   `kleinK c y = (1 + c^2 - 2 * c * cos y)⁻¹` with its exact cosine Fourier series.
3. Exact resonance integral (`klein_resonance_integral`) and derivative (`klein_resonance_deriv`):
   `2 * ∫ u in (-π)..π, kleinF (z + N * u) * kleinK c (z + (N - 1) * u) = -(4π b_n c^{nN}/(1-c²)) * (sin(n z) + kleinErr c n₀ z)`.
4. Exponential tail estimate (`kleinErr_norm_and_deriv_bound`):
   `|kleinErr c n₀ z| + |deriv (kleinErr c n₀) z| / n < 1 / 4`.
5. Exact `2n` simple zeros and `C¹`-stability (`exact_two_n_simple_zeros`).
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff Classical

namespace SurfaceCycles

/-! ## 1. Strictly increasing odd prime sequence `q_j > j`, `m_j = j q_j`, `b_j = e^{-m_j^2}` -/

/-- Recursive construction of strictly increasing odd primes `q_{j+1} > j + 1`. -/
noncomputable def kleinPrime : ℕ → ℕ
  | 0 => 3
  | j + 1 => Classical.choose (Nat.exists_infinite_primes (max (kleinPrime j + 1) (j + 3)))

theorem kleinPrime_prime : ∀ j : ℕ, Nat.Prime (kleinPrime j)
  | 0 => Nat.prime_three
  | j + 1 => (Classical.choose_spec (Nat.exists_infinite_primes (max (kleinPrime j + 1) (j + 3)))).2

theorem kleinPrime_strictMono : StrictMono kleinPrime := by
  refine strictMono_nat_of_lt_succ fun j => ?_
  have h := (Classical.choose_spec (Nat.exists_infinite_primes (max (kleinPrime j + 1) (j + 3)))).1
  exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_left _ _) h)

theorem kleinPrime_ge_three (j : ℕ) : 3 ≤ kleinPrime j := by
  have h0 : kleinPrime 0 = 3 := rfl
  rw [← h0]
  exact kleinPrime_strictMono.monotone (Nat.zero_le j)

theorem kleinPrime_odd (j : ℕ) : Odd (kleinPrime j) := by
  have hp := kleinPrime_prime j
  have hne2 : kleinPrime j ≠ 2 := by have := kleinPrime_ge_three j; omega
  exact hp.odd_of_ne_two hne2

theorem kleinPrime_gt (j : ℕ) : j + 1 < kleinPrime j := by
  cases j with
  | zero => simp [kleinPrime]
  | succ j =>
    have h := (Classical.choose_spec (Nat.exists_infinite_primes (max (kleinPrime j + 1) (j + 3)))).1
    have h2 : j + 3 ≤ kleinPrime (j + 1) := le_trans (le_max_right _ _) h
    omega

/-- Frequency `m_{j+1} = (j + 1) * q_{j+1}` (0-indexed). -/
noncomputable def kleinM (j : ℕ) : ℕ := (j + 1) * kleinPrime j

theorem kleinM_strictMono : StrictMono kleinM := by
  intro i j hij
  unfold kleinM
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.succ_lt_succ hij) (kleinPrime_strictMono hij)

theorem kleinM_ge_three (j : ℕ) : 3 ≤ kleinM j := by
  have h1 : 1 ≤ j + 1 := Nat.succ_pos j
  have h2 : 3 ≤ kleinPrime j := kleinPrime_ge_three j
  unfold kleinM
  nlinarith

theorem kleinM_ge_add_three (j : ℕ) : j + 3 ≤ kleinM j := by
  induction j with
  | zero => exact kleinM_ge_three 0
  | succ j ih =>
    have hlt : kleinM j < kleinM (j + 1) := kleinM_strictMono (Nat.lt_succ_self j)
    omega

/-- Fourier amplitude `b_{j+1} = exp (-m_{j+1}^2)` (0-indexed). -/
noncomputable def kleinB (j : ℕ) : ℝ := Real.exp (-((kleinM j : ℝ) ^ 2))

theorem kleinB_pos (j : ℕ) : 0 < kleinB j := Real.exp_pos _

/-- Exponential decay dominance: `kleinB j * (kleinM j)^k` is summable for every `k : ℕ`,
and bounded by a geometric series in `exp (-6)`. -/
lemma exp_neg_sq_le_exp_neg_six_mul {m : ℕ} (hm : 3 ≤ m) :
    Real.exp (-((m : ℝ) ^ 2)) ≤ Real.exp (-3 * (m : ℝ)) := by
  apply Real.exp_le_exp.mpr
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  nlinarith

lemma summable_kleinB_mul_pow (k : ℕ) :
    Summable (fun j : ℕ => kleinB j * ((kleinM j : ℝ) ^ k)) := by
  have hgeom' : Summable (fun j : ℕ => (Nat.factorial k : ℝ) * (Real.exp (-1)) ^ j) := by
    refine Summable.mul_left _ (summable_geometric_of_lt_one (le_of_lt (Real.exp_pos _)) ?_)
    rw [Real.exp_lt_one_iff]; norm_num
  refine Summable.of_nonneg_of_le (fun j => mul_nonneg (le_of_lt (kleinB_pos j)) (by positivity))
    (fun j => ?_) hgeom'
  have hm3 : (3 : ℝ) ≤ (kleinM j : ℝ) := by exact_mod_cast kleinM_ge_three j
  have hmj : (j : ℝ) + 3 ≤ (kleinM j : ℝ) := by exact_mod_cast kleinM_ge_add_three j
  have hpow : ((kleinM j : ℝ) ^ k) ≤ (Nat.factorial k : ℝ) * Real.exp (kleinM j : ℝ) := by
    have h1 := Real.pow_div_factorial_le_exp (kleinM j : ℝ) (by positivity) k
    have hfac : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    rwa [div_le_iff₀ hfac, mul_comm] at h1
  calc kleinB j * (kleinM j : ℝ) ^ k
      ≤ Real.exp (-((kleinM j : ℝ) ^ 2)) * ((Nat.factorial k : ℝ) * Real.exp (kleinM j : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow (le_of_lt (kleinB_pos j))
    _ = (Nat.factorial k : ℝ) * Real.exp (-((kleinM j : ℝ) ^ 2) + (kleinM j : ℝ)) := by
        rw [Real.exp_add]; ring
    _ ≤ (Nat.factorial k : ℝ) * Real.exp (-(j : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.mpr
        nlinarith
    _ = (Nat.factorial k : ℝ) * (Real.exp (-1)) ^ j := by
        rw [← Real.exp_natCast_mul]; congr 2; ring

/-! ## 2. The analytic function `F(x)` and Poisson kernel `K(y)` -/

/-- The odd, `2π`-periodic real analytic function `F(x) = ∑_{j ≥ 0} b_j sin(m_j x)`. -/
noncomputable def kleinF (x : ℝ) : ℝ :=
  ∑' j : ℕ, kleinB j * Real.sin ((kleinM j : ℝ) * x)

/-- Complex extension of `kleinF` to the entire complex plane (proving real analyticity of `kleinF`). -/
noncomputable def kleinFC (z : ℂ) : ℂ :=
  ∑' j : ℕ, (kleinB j : ℂ) * Complex.sin ((kleinM j : ℂ) * z)

lemma kleinF_summable (x : ℝ) :
    Summable (fun j : ℕ => kleinB j * Real.sin ((kleinM j : ℝ) * x)) := by
  refine Summable.of_norm_bounded (g := fun j => kleinB j * (kleinM j : ℝ) ^ 0)
    (summable_kleinB_mul_pow 0) fun j => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (kleinB_pos j), pow_zero, mul_one]
  exact mul_le_of_le_one_right (le_of_lt (kleinB_pos j)) (Real.abs_sin_le_one _)

theorem kleinF_odd (x : ℝ) : kleinF (-x) = -kleinF x := by
  unfold kleinF
  rw [← tsum_neg]
  congr 1; funext j
  rw [mul_neg, Real.sin_neg, mul_neg]

theorem kleinF_periodic (x : ℝ) : kleinF (x + 2 * Real.pi) = kleinF x := by
  unfold kleinF
  congr 1; funext j
  have h : (kleinM j : ℝ) * (x + 2 * Real.pi) = (kleinM j : ℝ) * x + (kleinM j : ℝ) * (2 * Real.pi) := by ring
  rw [h, Real.sin_add_nat_mul_two_pi]

/-- Term-by-term first derivative of `kleinF`. -/
theorem kleinF_hasDerivAt (x : ℝ) :
    HasDerivAt kleinF (∑' j : ℕ, kleinB j * (kleinM j : ℝ) * Real.cos ((kleinM j : ℝ) * x)) x := by
  have hbound : Summable (fun j : ℕ => kleinB j * (kleinM j : ℝ) ^ 1) := summable_kleinB_mul_pow 1
  have hderiv := hasDerivAt_tsum (u := fun j => kleinB j * (kleinM j : ℝ) ^ 1)
    (g := fun j t => kleinB j * Real.sin ((kleinM j : ℝ) * t))
    (g' := fun j t => kleinB j * (kleinM j : ℝ) * Real.cos ((kleinM j : ℝ) * t))
    hbound
    (fun j t => by
      have h1 : HasDerivAt (fun s => Real.sin ((kleinM j : ℝ) * s))
          (Real.cos ((kleinM j : ℝ) * t) * (kleinM j : ℝ)) t :=
        (Real.hasDerivAt_sin _).comp t (by simpa using (hasDerivAt_id t).const_mul (kleinM j : ℝ))
      convert h1.const_mul (kleinB j) using 1; ring)
    (fun j t => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (kleinB_pos j),
        abs_of_nonneg (Nat.cast_nonneg _), pow_one]
      exact mul_le_of_le_one_right (mul_nonneg (le_of_lt (kleinB_pos j)) (Nat.cast_nonneg _))
        (Real.abs_cos_le_one _))
    (kleinF_summable x) x
  exact hderiv

/-- Term-by-term second derivative of `kleinF`. -/
theorem kleinF_deriv_hasDerivAt (x : ℝ) :
    HasDerivAt (deriv kleinF)
      (∑' j : ℕ, -(kleinB j * ((kleinM j : ℝ) ^ 2) * Real.sin ((kleinM j : ℝ) * x))) x := by
  have hdeq : deriv kleinF = fun t => ∑' j : ℕ, kleinB j * (kleinM j : ℝ) * Real.cos ((kleinM j : ℝ) * t) := by
    funext t; exact (kleinF_hasDerivAt t).deriv
  rw [hdeq]
  have hbound : Summable (fun j : ℕ => kleinB j * (kleinM j : ℝ) ^ 2) := summable_kleinB_mul_pow 2
  have hs0 : Summable (fun j : ℕ => kleinB j * (kleinM j : ℝ) * Real.cos ((kleinM j : ℝ) * x)) := by
    refine Summable.of_norm_bounded (g := fun j => kleinB j * (kleinM j : ℝ) ^ 1)
      (summable_kleinB_mul_pow 1) fun j => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (kleinB_pos j),
      abs_of_nonneg (Nat.cast_nonneg _), pow_one]
    exact mul_le_of_le_one_right (mul_nonneg (le_of_lt (kleinB_pos j)) (Nat.cast_nonneg _))
      (Real.abs_cos_le_one _)
  exact hasDerivAt_tsum (u := fun j => kleinB j * (kleinM j : ℝ) ^ 2)
    (g := fun j t => kleinB j * (kleinM j : ℝ) * Real.cos ((kleinM j : ℝ) * t))
    (g' := fun j t => -(kleinB j * ((kleinM j : ℝ) ^ 2) * Real.sin ((kleinM j : ℝ) * t)))
    hbound
    (fun j t => by
      have h1 : HasDerivAt (fun s => Real.cos ((kleinM j : ℝ) * s))
          (-Real.sin ((kleinM j : ℝ) * t) * (kleinM j : ℝ)) t :=
        (Real.hasDerivAt_cos _).comp t (by simpa using (hasDerivAt_id t).const_mul (kleinM j : ℝ))
      convert h1.const_mul (kleinB j * (kleinM j : ℝ)) using 1; ring)
    (fun j t => by
      rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_of_pos (kleinB_pos j),
        abs_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_right (mul_nonneg (le_of_lt (kleinB_pos j)) (sq_nonneg _))
        (Real.abs_sin_le_one _))
    hs0 x

/-- Uniform `C²` bounds on `kleinF`. -/
theorem kleinF_C2_bounds :
    ∃ M > 0, ∀ x : ℝ, |kleinF x| ≤ M ∧ |deriv kleinF x| ≤ M ∧ |deriv (deriv kleinF) x| ≤ M := by
  let M0 := ∑' j : ℕ, kleinB j * (kleinM j : ℝ) ^ 0
  let M1 := ∑' j : ℕ, kleinB j * (kleinM j : ℝ) ^ 1
  let M2 := ∑' j : ℕ, kleinB j * (kleinM j : ℝ) ^ 2
  refine ⟨max (max M0 M1) M2 + 1, ?_, fun x => ?_⟩
  · have hM0 : 0 ≤ M0 := tsum_nonneg fun j => mul_nonneg (le_of_lt (kleinB_pos j)) (by positivity)
    linarith [le_max_left M0 M1, le_max_left (max M0 M1) M2]
  · refine ⟨?_, ?_, ?_⟩
    · have h0 : |kleinF x| ≤ M0 := by
        unfold kleinF M0
        calc |∑' j, kleinB j * Real.sin ((kleinM j : ℝ) * x)|
            ≤ ∑' j, ‖kleinB j * Real.sin ((kleinM j : ℝ) * x)‖ := norm_tsum_le_tsum_norm (kleinF_summable x).norm
          _ ≤ ∑' j, kleinB j * (kleinM j : ℝ) ^ 0 :=
            (kleinF_summable x).norm.tsum_le_tsum (fun j => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (kleinB_pos j), pow_zero, mul_one]
              exact mul_le_of_le_one_right (le_of_lt (kleinB_pos j)) (Real.abs_sin_le_one _))
              (summable_kleinB_mul_pow 0)
      linarith [le_max_left M0 M1, le_max_left (max M0 M1) M2]
    · have h1 : |deriv kleinF x| ≤ M1 := by
        rw [(kleinF_hasDerivAt x).deriv]
        have hs : Summable (fun j => kleinB j * (kleinM j : ℝ) * Real.cos ((kleinM j : ℝ) * x)) := by
          refine Summable.of_norm_bounded (g := fun j => kleinB j * (kleinM j : ℝ) ^ 1)
            (summable_kleinB_mul_pow 1) fun j => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (kleinB_pos j),
            abs_of_nonneg (Nat.cast_nonneg _), pow_one]
          exact mul_le_of_le_one_right (mul_nonneg (le_of_lt (kleinB_pos j)) (Nat.cast_nonneg _))
            (Real.abs_cos_le_one _)
        calc |∑' j, kleinB j * (kleinM j : ℝ) * Real.cos ((kleinM j : ℝ) * x)|
            ≤ ∑' j, ‖kleinB j * (kleinM j : ℝ) * Real.cos ((kleinM j : ℝ) * x)‖ :=
              norm_tsum_le_tsum_norm hs.norm
          _ ≤ M1 := hs.norm.tsum_le_tsum (fun j => by
              rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (kleinB_pos j),
                abs_of_nonneg (Nat.cast_nonneg _), pow_one]
              exact mul_le_of_le_one_right (mul_nonneg (le_of_lt (kleinB_pos j)) (Nat.cast_nonneg _))
                (Real.abs_cos_le_one _))
              (summable_kleinB_mul_pow 1)
      linarith [le_max_right M0 M1, le_max_left (max M0 M1) M2]
    · have h2 : |deriv (deriv kleinF) x| ≤ M2 := by
        rw [(kleinF_deriv_hasDerivAt x).deriv]
        have hs : Summable (fun j => -(kleinB j * ((kleinM j : ℝ) ^ 2) * Real.sin ((kleinM j : ℝ) * x))) := by
          refine Summable.of_norm_bounded (g := fun j => kleinB j * (kleinM j : ℝ) ^ 2)
            (summable_kleinB_mul_pow 2) fun j => ?_
          rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_of_pos (kleinB_pos j),
            abs_of_nonneg (sq_nonneg _)]
          exact mul_le_of_le_one_right (mul_nonneg (le_of_lt (kleinB_pos j)) (sq_nonneg _))
            (Real.abs_sin_le_one _)
        calc |∑' j, -(kleinB j * ((kleinM j : ℝ) ^ 2) * Real.sin ((kleinM j : ℝ) * x))|
            ≤ ∑' j, ‖-(kleinB j * ((kleinM j : ℝ) ^ 2) * Real.sin ((kleinM j : ℝ) * x))‖ :=
              norm_tsum_le_tsum_norm hs.norm
          _ ≤ M2 := hs.norm.tsum_le_tsum (fun j => by
              rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_of_pos (kleinB_pos j),
                abs_of_nonneg (sq_nonneg _)]
              exact mul_le_of_le_one_right (mul_nonneg (le_of_lt (kleinB_pos j)) (sq_nonneg _))
                (Real.abs_sin_le_one _))
              (summable_kleinB_mul_pow 2)
      linarith [le_max_right (max M0 M1) M2]

/-- Real analyticity of `kleinF` on all of `ℝ` (via complex power series / holomorphicity of `kleinFC`). -/
theorem kleinF_analytic : AnalyticOnNhd ℝ kleinF Set.univ := by
  have hdiffC : Differentiable ℂ kleinFC := by
    intro z₀
    set R := ‖z₀‖ + 1
    have hR : 0 < R := by positivity
    have hbound : Summable (fun j : ℕ => kleinB j * (kleinM j : ℝ) * Real.exp ((kleinM j : ℝ) * R)) := by
      obtain ⟨N, hN⟩ := exists_nat_gt (R + 3)
      have hgeom : Summable (fun j : ℕ => Real.exp (-(j : ℝ))) := by
        have h := summable_geometric_of_lt_one (le_of_lt (Real.exp_pos (-1))) (by rw [Real.exp_lt_one_iff]; norm_num)
        convert h using 1; funext j; rw [← Real.exp_natCast_mul]; congr 1; ring
      refine (summable_nat_add_iff N).mp ?_
      refine Summable.of_nonneg_of_le (fun j => mul_nonneg (mul_nonneg (le_of_lt (kleinB_pos _)) (Nat.cast_nonneg _))
        (le_of_lt (Real.exp_pos _))) (fun j => ?_) ((summable_nat_add_iff N).mpr hgeom)
      have hm_ge : (N : ℝ) + (j : ℝ) + 3 ≤ (kleinM (j + N) : ℝ) := by
        have h1 : (j + N + 3 : ℝ) ≤ (kleinM (j + N) : ℝ) := by exact_mod_cast kleinM_ge_add_three (j + N)
        linarith
      have hm_le_exp : (kleinM (j + N) : ℝ) ≤ Real.exp (kleinM (j + N) : ℝ) := by
        linarith [Real.add_one_le_exp (kleinM (j + N) : ℝ)]
      calc kleinB (j + N) * (kleinM (j + N) : ℝ) * Real.exp ((kleinM (j + N) : ℝ) * R)
          ≤ Real.exp (-((kleinM (j + N) : ℝ) ^ 2)) * Real.exp (kleinM (j + N) : ℝ) *
              Real.exp ((kleinM (j + N) : ℝ) * R) := by
            unfold kleinB
            gcongr
        _ = Real.exp (-((kleinM (j + N) : ℝ) ^ 2) + (kleinM (j + N) : ℝ) + (kleinM (j + N) : ℝ) * R) := by
            rw [← Real.exp_add, ← Real.exp_add]
        _ ≤ Real.exp (-((j + N : ℕ) : ℝ)) := by
            apply Real.exp_le_exp.mpr
            push_cast
            nlinarith
    have hbound0 : Summable (fun j : ℕ => kleinB j * Real.exp ((kleinM j : ℝ) * R)) := by
      refine Summable.of_nonneg_of_le (fun j => mul_nonneg (le_of_lt (kleinB_pos j)) (le_of_lt (Real.exp_pos _)))
        (fun j => ?_) hbound
      have hm1 : (1 : ℝ) ≤ (kleinM j : ℝ) := by have := kleinM_ge_three j; exact_mod_cast (by omega : 1 ≤ kleinM j)
      have h1 : kleinB j * 1 ≤ kleinB j * (kleinM j : ℝ) :=
        mul_le_mul_of_nonneg_left hm1 (le_of_lt (kleinB_pos j))
      rw [mul_one] at h1
      exact mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
    have hsin_bound : ∀ (m : ℕ) (z : ℂ), ‖z‖ < R →
        ‖Complex.sin ((m : ℂ) * z)‖ ≤ Real.exp ((m : ℝ) * R) ∧
        ‖Complex.cos ((m : ℂ) * z)‖ ≤ Real.exp ((m : ℝ) * R) := by
      intro m z hz
      have him : |((m : ℂ) * z).im| ≤ (m : ℝ) * R := by
        rw [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero, abs_mul,
          abs_of_nonneg (Nat.cast_nonneg m)]
        exact mul_le_mul_of_nonneg_left (le_trans (Complex.abs_im_le_norm z) (le_of_lt hz)) (Nat.cast_nonneg m)
      have hexp_le : ∀ w : ℂ, |w.im| ≤ (m : ℝ) * R →
          ‖Complex.exp (w * Complex.I)‖ ≤ Real.exp ((m : ℝ) * R) ∧
          ‖Complex.exp (-w * Complex.I)‖ ≤ Real.exp ((m : ℝ) * R) := by
        intro w hw
        rw [Complex.norm_exp, Complex.norm_exp]
        simp only [Complex.mul_re, Complex.I_re, mul_zero, Complex.I_im, mul_one, zero_sub,
          Complex.neg_re, Complex.neg_im, neg_neg]
        constructor <;> apply Real.exp_le_exp.mpr <;> linarith [neg_le_abs w.im, le_abs_self w.im]
      have hb := hexp_le ((m : ℂ) * z) him
      constructor
      · rw [Complex.sin, norm_div, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
        calc ‖Complex.exp (-((m : ℂ) * z) * Complex.I) - Complex.exp ((m : ℂ) * z * Complex.I)‖ / 2
            ≤ (‖Complex.exp (-((m : ℂ) * z) * Complex.I)‖ + ‖Complex.exp ((m : ℂ) * z * Complex.I)‖) / 2 := by
              gcongr; exact norm_sub_le _ _
          _ ≤ (Real.exp ((m : ℝ) * R) + Real.exp ((m : ℝ) * R)) / 2 := by linarith [hb.1, hb.2]
          _ = Real.exp ((m : ℝ) * R) := by ring
      · rw [Complex.cos, norm_div, Complex.norm_ofNat]
        calc ‖Complex.exp ((m : ℂ) * z * Complex.I) + Complex.exp (-((m : ℂ) * z) * Complex.I)‖ / 2
            ≤ (‖Complex.exp ((m : ℂ) * z * Complex.I)‖ + ‖Complex.exp (-((m : ℂ) * z) * Complex.I)‖) / 2 := by
              gcongr; exact norm_add_le _ _
          _ ≤ (Real.exp ((m : ℝ) * R) + Real.exp ((m : ℝ) * R)) / 2 := by linarith [hb.1, hb.2]
          _ = Real.exp ((m : ℝ) * R) := by ring
    have hz0_mem : z₀ ∈ Metric.ball (0 : ℂ) R := by simp [R]
    have hs0 : Summable (fun j : ℕ => (kleinB j : ℂ) * Complex.sin ((kleinM j : ℂ) * z₀)) := by
      refine Summable.of_norm_bounded hbound0 fun j => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (kleinB_pos j)]
      exact mul_le_mul_of_nonneg_left (hsin_bound (kleinM j) z₀ (by simpa using hz0_mem)).1
        (le_of_lt (kleinB_pos j))
    have hhd := hasDerivAt_tsum_of_isPreconnected
      (u := fun j => kleinB j * (kleinM j : ℝ) * Real.exp ((kleinM j : ℝ) * R))
      (g := fun j z => (kleinB j : ℂ) * Complex.sin ((kleinM j : ℂ) * z))
      (g' := fun j z => (kleinB j : ℂ) * (kleinM j : ℂ) * Complex.cos ((kleinM j : ℂ) * z))
      (t := Metric.ball (0 : ℂ) R) hbound Metric.isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected
      (fun j z _ => by
        have h1 : HasDerivAt (fun w => Complex.sin ((kleinM j : ℂ) * w))
            (Complex.cos ((kleinM j : ℂ) * z) * (kleinM j : ℂ)) z :=
          (Complex.hasDerivAt_sin _).comp z (by simpa using (hasDerivAt_id z).const_mul (kleinM j : ℂ))
        convert h1.const_mul (kleinB j : ℂ) using 1; ring)
      (fun j z hz => by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (kleinB_pos j),
          Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left (hsin_bound (kleinM j) z (by simpa using hz)).2
          (mul_nonneg (le_of_lt (kleinB_pos j)) (Nat.cast_nonneg _)))
      hz0_mem hs0 hz0_mem
    exact hhd.differentiableAt
  have hanC : AnalyticOnNhd ℂ kleinFC Set.univ :=
    hdiffC.differentiableOn.analyticOnNhd isOpen_univ
  intro x _
  have hreal_eq : ∀ t : ℝ, (kleinF t : ℂ) = kleinFC (t : ℂ) := by
    intro t
    unfold kleinF kleinFC
    rw [Complex.ofReal_tsum]
    congr 1; funext j
    simp [Complex.ofReal_sin]
  have h1 : AnalyticAt ℝ (fun t : ℝ => Complex.re (kleinFC (t : ℂ))) x := by
    have hcomp : AnalyticAt ℝ (fun t : ℝ => kleinFC (t : ℂ)) x :=
      (hanC (x : ℂ) trivial).restrictScalars.comp (Complex.ofRealCLM.analyticAt x)
    exact (Complex.reCLM.analyticAt _).comp hcomp
  refine h1.congr (Filter.Eventually.of_forall fun t => ?_)
  change (kleinFC (t : ℂ)).re = kleinF t
  rw [← hreal_eq t, Complex.ofReal_re]

/-! ## 3. Poisson kernel `K(y)` and its exact cosine Fourier series -/

/-- Poisson kernel `K(y) = 1 / (1 + c² - 2 c cos y)` (`0 < c < 1`). -/
noncomputable def kleinK (c y : ℝ) : ℝ :=
  (1 + c ^ 2 - 2 * c * Real.cos y)⁻¹

lemma kleinK_denom_pos {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (y : ℝ) :
    0 < 1 + c ^ 2 - 2 * c * Real.cos y := by
  have hcos : Real.cos y ≤ 1 := Real.cos_le_one y
  have hsq : 0 < (1 - c) ^ 2 := sq_pos_of_pos (sub_pos.mpr hc1)
  nlinarith

theorem kleinK_pos {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (y : ℝ) : 0 < kleinK c y :=
  inv_pos.mpr (kleinK_denom_pos hc0 hc1 y)

theorem kleinK_even (c y : ℝ) : kleinK c (-y) = kleinK c y := by
  simp [kleinK, Real.cos_neg]

theorem kleinK_periodic (c y : ℝ) : kleinK c (y + 2 * Real.pi) = kleinK c y := by
  simp [kleinK, Real.cos_add_two_pi]

theorem kleinK_analytic {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    AnalyticOnNhd ℝ (kleinK c) Set.univ := by
  intro y _
  have hdenom : AnalyticAt ℝ (fun t : ℝ => 1 + c ^ 2 - 2 * c * Real.cos t) y :=
    analyticAt_const.sub (analyticAt_const.mul Real.analyticAt_cos)
  exact hdenom.inv (ne_of_gt (kleinK_denom_pos hc0 hc1 y))

/-- Exact Fourier cosine series of the Poisson kernel `kleinK c y` for `0 < c < 1`. -/
theorem kleinK_fourier_hasSum {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (y : ℝ) :
    HasSum (fun k : ℕ => (2 * c ^ (k + 1) / (1 - c ^ 2)) * Real.cos (((k + 1 : ℕ) : ℝ) * y))
      (kleinK c y - (1 - c ^ 2)⁻¹) := by
  set w : ℂ := (c : ℂ) * Complex.exp ((y : ℂ) * Complex.I)
  have hw_norm : ‖w‖ < 1 := by
    simp only [w, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hc1
  have hgeom : HasSum (fun k : ℕ => w ^ k) (1 - w)⁻¹ := hasSum_geometric_of_norm_lt_one hw_norm
  have hshift : HasSum (fun k : ℕ => w ^ (k + 1)) (w * (1 - w)⁻¹) := by
    simpa [pow_succ'] using hgeom.mul_left w
  have hre := Complex.reCLM.hasSum hshift
  have hterm : ∀ k : ℕ, (w ^ (k + 1)).re = c ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * y) := by
    intro k
    have hpow : w ^ (k + 1) = ((c ^ (k + 1) : ℝ) : ℂ) * Complex.exp ((((k + 1 : ℕ) : ℝ) * y : ℝ) * Complex.I) := by
      simp only [w, mul_pow, ← Complex.ofReal_pow, ← Complex.exp_natCast_mul]
      congr 2; push_cast; ring
    have hexp : Complex.exp ((((k + 1 : ℕ) : ℝ) * y : ℝ) * Complex.I) =
        (Real.cos (((k + 1 : ℕ) : ℝ) * y) : ℂ) + (Real.sin (((k + 1 : ℕ) : ℝ) * y) : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    rw [hpow, hexp]
    simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, sub_zero, add_zero, mul_one]
  have hsum_re : (w * (1 - w)⁻¹).re = (c * Real.cos y - c ^ 2) / (1 + c ^ 2 - 2 * c * Real.cos y) := by
    have hw_eq : w = ((c * Real.cos y : ℝ) : ℂ) + ((c * Real.sin y : ℝ) : ℂ) * Complex.I := by
      have hexp : Complex.exp ((y : ℂ) * Complex.I) =
          (Real.cos y : ℂ) + (Real.sin y : ℂ) * Complex.I := by
        rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
      dsimp only [w]
      rw [hexp]
      push_cast; ring
    have h1w : 1 - w = ((1 - c * Real.cos y : ℝ) : ℂ) + ((-(c * Real.sin y) : ℝ) : ℂ) * Complex.I := by
      rw [hw_eq]; push_cast; ring
    have hns : Complex.normSq (1 - w) = 1 + c ^ 2 - 2 * c * Real.cos y := by
      rw [h1w, Complex.normSq_add_mul_I]
      have hsc := Real.sin_sq_add_cos_sq y
      nlinarith
    have hw_re : w.re = c * Real.cos y := by
      rw [hw_eq]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    have hw_im : w.im = c * Real.sin y := by
      rw [hw_eq]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_one, zero_mul, zero_add, add_zero]
    have h1w_re : (1 - w).re = 1 - c * Real.cos y := by simp [hw_re]
    have h1w_im : (1 - w).im = -(c * Real.sin y) := by simp [hw_im]
    rw [Complex.mul_re, Complex.inv_re, Complex.inv_im, hns, hw_re, hw_im, h1w_re, h1w_im]
    have hsc := Real.sin_sq_add_cos_sq y
    have hd : 1 + c ^ 2 - 2 * c * Real.cos y ≠ 0 := ne_of_gt (kleinK_denom_pos hc0 hc1 y)
    have hnum : c * Real.cos y * (1 - c * Real.cos y) - c * Real.sin y * (c * Real.sin y) =
        c * Real.cos y - c ^ 2 := by nlinarith
    calc c * Real.cos y * ((1 - c * Real.cos y) / (1 + c ^ 2 - 2 * c * Real.cos y)) -
          c * Real.sin y * (- -(c * Real.sin y) / (1 + c ^ 2 - 2 * c * Real.cos y))
        = (c * Real.cos y * (1 - c * Real.cos y) - c * Real.sin y * (c * Real.sin y)) /
            (1 + c ^ 2 - 2 * c * Real.cos y) := by ring
      _ = (c * Real.cos y - c ^ 2) / (1 + c ^ 2 - 2 * c * Real.cos y) := by rw [hnum]
  have h1c2 : 1 - c ^ 2 ≠ 0 := by nlinarith
  have hd : 1 + c ^ 2 - 2 * c * Real.cos y ≠ 0 := ne_of_gt (kleinK_denom_pos hc0 hc1 y)
  have hscaled := hre.mul_left (2 / (1 - c ^ 2))
  convert hscaled using 1
  · funext k
    change (2 * c ^ (k + 1) / (1 - c ^ 2)) * Real.cos (((k + 1 : ℕ) : ℝ) * y) =
      2 / (1 - c ^ 2) * (w ^ (k + 1)).re
    rw [hterm k]; ring
  · change kleinK c y - (1 - c ^ 2)⁻¹ = 2 / (1 - c ^ 2) * (w * (1 - w)⁻¹).re
    rw [hsum_re]
    unfold kleinK
    rw [inv_sub_inv hd h1c2]
    field_simp [hd, h1c2]
    ring

/-! ## 4. Exact resonance integral, exponential tail `< 1/4`, and `2n` simple zeros -/

/-- The integrand `H(z, u) = F(z + N u) * K(z + (N - 1) u)` with `N = q_n + 1` (0-indexed `n₀ = n - 1`). -/
noncomputable def kleinH (c : ℝ) (n₀ : ℕ) (z u : ℝ) : ℝ :=
  kleinF (z + ((kleinPrime n₀ + 1 : ℕ) : ℝ) * u) *
    kleinK c (z + (kleinPrime n₀ : ℝ) * u)

/-- Tail error `E_n(z)` in the normalized limiting return displacement (§2.1). -/
noncomputable def kleinErr (c : ℝ) (n₀ : ℕ) (z : ℝ) : ℝ :=
  ∑' j : ℕ,
    if n₀ < j ∧ kleinPrime n₀ ∣ kleinM j then
      (kleinB j / kleinB n₀) *
        c ^ ((kleinPrime n₀ + 1) * (kleinM j / kleinPrime n₀ - (n₀ + 1))) *
        Real.sin (((kleinM j / kleinPrime n₀ : ℕ) : ℝ) * z)
    else 0

/-- Elementary trig orthogonality integral on `[-π, π]`. -/
lemma integral_sin_add_int_mul (a : ℝ) (k : ℤ) :
    ∫ u in (-Real.pi)..Real.pi, Real.sin (a + (k : ℝ) * u) =
      if k = 0 then 2 * Real.pi * Real.sin a else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, zero_mul, add_zero, intervalIntegral.integral_const, smul_eq_mul,
      ↓reduceIte]
    ring
  · simp only [hk, ↓reduceIte]
    have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hderiv : ∀ u ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun t => -(Real.cos (a + (k : ℝ) * t) / (k : ℝ))) (Real.sin (a + (k : ℝ) * u)) u := by
      intro u _
      have h1 : HasDerivAt (fun t => a + (k : ℝ) * t) (0 + (k : ℝ) * 1) u :=
        (hasDerivAt_const u a).add ((hasDerivAt_id u).const_mul (k : ℝ))
      rw [zero_add, mul_one] at h1
      have h2 : HasDerivAt (fun t => Real.cos (a + (k : ℝ) * t)) (-Real.sin (a + (k : ℝ) * u) * (k : ℝ)) u := by
        simpa [Function.comp_def] using (Real.hasDerivAt_cos (a + (k : ℝ) * u)).comp u h1
      have h3 : HasDerivAt (fun t => -(Real.cos (a + (k : ℝ) * t) / (k : ℝ)))
          (-((-Real.sin (a + (k : ℝ) * u) * (k : ℝ)) / (k : ℝ))) u :=
        (h2.div_const (k : ℝ)).neg
      have hval : -((-Real.sin (a + (k : ℝ) * u) * (k : ℝ)) / (k : ℝ)) = Real.sin (a + (k : ℝ) * u) := by
        field_simp [hkR]
      rwa [hval] at h3
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_sin.comp (continuous_const.add (continuous_const.mul continuous_id))).intervalIntegrable _ _)]
    have hcos_eq : Real.cos (a + (k : ℝ) * Real.pi) = Real.cos (a + (k : ℝ) * (-Real.pi)) := by
      have hdiff : a + (k : ℝ) * Real.pi = (a + (k : ℝ) * (-Real.pi)) + (k : ℤ) * (2 * Real.pi) := by ring
      rw [hdiff, Real.cos_add_int_mul_two_pi]
    rw [hcos_eq, sub_self]

lemma sin_mul_cos_eq (A B : ℝ) :
    Real.sin A * Real.cos B = (1 / 2 : ℝ) * Real.sin (A + B) + (1 / 2 : ℝ) * Real.sin (A - B) := by
  linarith [Real.sin_add A B, Real.sin_sub A B]

lemma integral_sin_mul_cos_resonance (m N l : ℕ) (hm : 0 < m) (hN : 1 < N) (_hl : 0 < l) (z : ℝ) :
    ∫ u in (-Real.pi)..Real.pi,
      Real.sin ((m : ℝ) * (z + (N : ℝ) * u)) * Real.cos ((l : ℝ) * (z + ((N - 1 : ℕ) : ℝ) * u)) =
      if m * N = l * (N - 1) then
        Real.pi * Real.sin (((m : ℤ) - (l : ℤ) : ℝ) * z)
      else 0 := by
  set k₁ : ℤ := ((m * N + l * (N - 1) : ℕ) : ℤ)
  set k₂ : ℤ := ((m * N : ℕ) : ℤ) - ((l * (N - 1) : ℕ) : ℤ)
  have hps : ∀ u : ℝ,
      Real.sin ((m : ℝ) * (z + (N : ℝ) * u)) * Real.cos ((l : ℝ) * (z + ((N - 1 : ℕ) : ℝ) * u)) =
        (1 / 2 : ℝ) * Real.sin (((m : ℝ) + (l : ℝ)) * z + (k₁ : ℝ) * u) +
        (1 / 2 : ℝ) * Real.sin ((((m : ℤ) - (l : ℤ) : ℝ) * z) + (k₂ : ℝ) * u) := by
    intro u
    rw [sin_mul_cos_eq]
    simp only [k₁, k₂]
    congr 1 <;> congr 1 <;> congr 1 <;> (push_cast; ring)
  simp_rw [hps]
  have hint1 : IntervalIntegrable
      (fun u => (1 / 2 : ℝ) * Real.sin (((m : ℝ) + (l : ℝ)) * z + (k₁ : ℝ) * u))
      volume (-Real.pi) Real.pi :=
    (continuous_const.mul (Real.continuous_sin.comp
      (continuous_const.add (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  have hint2 : IntervalIntegrable
      (fun u => (1 / 2 : ℝ) * Real.sin ((((m : ℤ) - (l : ℤ) : ℝ) * z) + (k₂ : ℝ) * u))
      volume (-Real.pi) Real.pi :=
    (continuous_const.mul (Real.continuous_sin.comp
      (continuous_const.add (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hint1 hint2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_sin_add_int_mul, integral_sin_add_int_mul]
  have hpos_sum : k₁ ≠ 0 := by
    have : 0 < m * N := Nat.mul_pos hm (by omega)
    dsimp only [k₁]; omega
  simp only [hpos_sum, ↓reduceIte, mul_zero, zero_add]
  have hiff : k₂ = 0 ↔ m * N = l * (N - 1) := by dsimp only [k₂]; omega
  by_cases heq : m * N = l * (N - 1)
  · simp only [hiff.mpr heq, heq, ↓reduceIte]; ring
  · simp only [mt hiff.mp heq, heq, ↓reduceIte, mul_zero]

/-- Helper: swap `intervalIntegral` on `[-π, π]` with a dominated `tsum`. -/
lemma intervalIntegral_tsum_neg_pi_pi {f : ℕ → ℝ → ℝ}
    (hf : ∀ j, Continuous (f j))
    {u : ℕ → ℝ} (hu : Summable u)
    (hbound : ∀ j x, x ∈ Ioc (-Real.pi) Real.pi → ‖f j x‖ ≤ u j) :
    ∫ x in (-Real.pi)..Real.pi, ∑' j, f j x = ∑' j, ∫ x in (-Real.pi)..Real.pi, f j x := by
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [intervalIntegral.integral_of_le hle]
  simp_rw [intervalIntegral.integral_of_le hle]
  have hmeas : ∀ j, AEStronglyMeasurable (f j) (volume.restrict (Ioc (-Real.pi) Real.pi)) :=
    fun j => (hf j).aestronglyMeasurable
  have hnorm_sum : Summable (fun j => ∫ x in Ioc (-Real.pi) Real.pi, ‖f j x‖) := by
    refine Summable.of_nonneg_of_le (fun j => setIntegral_nonneg measurableSet_Ioc (fun _ _ => norm_nonneg _))
      (fun j => ?_) (hu.mul_left (2 * Real.pi))
    calc ∫ x in Ioc (-Real.pi) Real.pi, ‖f j x‖
        ≤ ∫ _ in Ioc (-Real.pi) Real.pi, u j := by
          have hint_c : IntegrableOn (fun _ : ℝ => u j) (Ioc (-Real.pi) Real.pi) volume :=
            integrableOn_const (hs := measure_Ioc_lt_top.ne)
          exact setIntegral_mono_on ((hf j).norm.integrableOn_Ioc) hint_c
            measurableSet_Ioc (hbound j)
      _ = (2 * Real.pi) * u j := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc]
          have hnn : 0 ≤ Real.pi - -Real.pi := by linarith [Real.pi_pos]
          rw [ENNReal.toReal_ofReal hnn]; ring
  have hint_j : ∀ j, Integrable (f j) (volume.restrict (Ioc (-Real.pi) Real.pi)) :=
    fun j => (hf j).integrableOn_Ioc
  exact (MeasureTheory.integral_tsum_of_summable_integral_norm hint_j hnorm_sum).symm

/-- Exact resonance integral (eq. in §2.1):
`2 * ∫_{-π}^{π} H(z, u) du = -(4π b_n c^{n N} / (1 - c²)) * (sin(n z) + E_n(z))`. -/
theorem klein_resonance_integral {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (n₀ : ℕ) (z : ℝ) :
    2 * (∫ u in (-Real.pi)..Real.pi, kleinH c n₀ z u) =
      -(4 * Real.pi * kleinB n₀ * c ^ ((n₀ + 1) * (kleinPrime n₀ + 1)) / (1 - c ^ 2)) *
        (Real.sin (((n₀ + 1 : ℕ) : ℝ) * z) + kleinErr c n₀ z) := by
  set qn := kleinPrime n₀
  set N := qn + 1
  have hqn_ge3 : 3 ≤ qn := kleinPrime_ge_three n₀
  have hqn_prime : Nat.Prime qn := kleinPrime_prime n₀
  have h1c2_pos : 0 < 1 - c ^ 2 := by nlinarith
  -- Step 1: expand `kleinF` as a uniformly convergent `tsum` over `j : ℕ`, swap integral and `tsum`:
  have hK_max : ∀ y, kleinK c y ≤ ((1 - c) ^ 2)⁻¹ := by
    intro y
    unfold kleinK
    apply inv_anti₀ (sq_pos_of_pos (sub_pos.mpr hc1))
    have hcos : Real.cos y ≤ 1 := Real.cos_le_one y
    nlinarith
  have hswap1 : ∫ u in (-Real.pi)..Real.pi, kleinH c n₀ z u =
      ∑' j : ℕ, kleinB j * ∫ u in (-Real.pi)..Real.pi,
        Real.sin ((kleinM j : ℝ) * (z + (N : ℝ) * u)) * kleinK c (z + (qn : ℝ) * u) := by
    have hfun : (fun u => kleinH c n₀ z u) =
        fun u => ∑' j : ℕ, kleinB j * Real.sin ((kleinM j : ℝ) * (z + (N : ℝ) * u)) *
          kleinK c (z + (qn : ℝ) * u) := by
      funext u
      unfold kleinH kleinF
      rw [← tsum_mul_right]
    rw [hfun]
    have hsum_bound : Summable (fun j : ℕ => kleinB j * ((1 - c) ^ 2)⁻¹) :=
      ((summable_kleinB_mul_pow 0).congr (fun j => by simp)).mul_right _
    rw [intervalIntegral_tsum_neg_pi_pi
      (f := fun j u => kleinB j * Real.sin ((kleinM j : ℝ) * (z + (N : ℝ) * u)) * kleinK c (z + (qn : ℝ) * u))
      (fun j => (continuous_const.mul (Real.continuous_sin.comp
        (continuous_const.mul (continuous_const.add (continuous_const.mul continuous_id))))).mul
        ((kleinK_analytic hc0 hc1).continuousOn.comp_continuous
          (continuous_const.add (continuous_const.mul continuous_id)) (fun _ => trivial)))
      hsum_bound
      (fun j u _ => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (kleinB_pos j),
          abs_of_pos (kleinK_pos hc0 hc1 _)]
        have h1 : kleinB j * |Real.sin ((kleinM j : ℝ) * (z + (N : ℝ) * u))| ≤ kleinB j :=
          mul_le_of_le_one_right (le_of_lt (kleinB_pos j)) (Real.abs_sin_le_one _)
        exact mul_le_mul h1 (hK_max _) (le_of_lt (kleinK_pos hc0 hc1 _)) (le_of_lt (kleinB_pos j)))]
    congr 1; funext j
    simp_rw [mul_assoc]
    rw [intervalIntegral.integral_const_mul]
  -- Step 2: compute each term `∫_{-π}^{π} sin(m_j (z + N u)) * K(z + q_n u) du` via Fourier series of `K`!
  have hsingle : ∀ j : ℕ,
      ∫ u in (-Real.pi)..Real.pi,
        Real.sin ((kleinM j : ℝ) * (z + (N : ℝ) * u)) * kleinK c (z + (qn : ℝ) * u) =
        if qn ∣ kleinM j then
          -(2 * Real.pi / (1 - c ^ 2)) * c ^ (N * (kleinM j / qn)) *
            Real.sin (((kleinM j / qn : ℕ) : ℝ) * z)
        else 0 := by
    intro j
    have hK_eq : ∀ u : ℝ,
        Real.sin ((kleinM j : ℝ) * (z + (N : ℝ) * u)) * kleinK c (z + (qn : ℝ) * u) =
          Real.sin ((kleinM j : ℝ) * (z + (N : ℝ) * u)) * (1 - c ^ 2)⁻¹ +
          Real.sin ((kleinM j : ℝ) * (z + (N : ℝ) * u)) *
            ∑' k : ℕ, (2 * c ^ (k + 1) / (1 - c ^ 2)) *
              Real.cos (((k + 1 : ℕ) : ℝ) * (z + (qn : ℝ) * u)) := by
      intro u
      have hs := (kleinK_fourier_hasSum hc0 hc1 (z + (qn : ℝ) * u)).tsum_eq
      rw [hs]; ring
    simp_rw [hK_eq]
    have hconst_int : IntervalIntegrable
        (fun u => Real.sin ((kleinM j : ℝ) * (z + (N : ℝ) * u)) * (1 - c ^ 2)⁻¹)
        volume (-Real.pi) Real.pi :=
      ((Real.continuous_sin.comp
        (continuous_const.mul (continuous_const.add (continuous_const.mul continuous_id)))).mul
        continuous_const).intervalIntegrable _ _
    have htsum_int : IntervalIntegrable
        (fun u => Real.sin ((kleinM j : ℝ) * (z + (N : ℝ) * u)) *
          ∑' k : ℕ, (2 * c ^ (k + 1) / (1 - c ^ 2)) *
            Real.cos (((k + 1 : ℕ) : ℝ) * (z + (qn : ℝ) * u)))
        volume (-Real.pi) Real.pi := by
      have heq_f : (fun u => Real.sin ((kleinM j : ℝ) * (z + (N : ℝ) * u)) *
          ∑' k : ℕ, (2 * c ^ (k + 1) / (1 - c ^ 2)) *
            Real.cos (((k + 1 : ℕ) : ℝ) * (z + (qn : ℝ) * u))) =
          fun u => Real.sin ((kleinM j : ℝ) * (z + (N : ℝ) * u)) *
            (kleinK c (z + (qn : ℝ) * u) - (1 - c ^ 2)⁻¹) := by
        funext u; rw [(kleinK_fourier_hasSum hc0 hc1 (z + (qn : ℝ) * u)).tsum_eq]
      rw [heq_f]
      exact ((Real.continuous_sin.comp
        (continuous_const.mul (continuous_const.add (continuous_const.mul continuous_id)))).mul
        (((kleinK_analytic hc0 hc1).continuousOn.comp_continuous
          (continuous_const.add (continuous_const.mul continuous_id)) (fun _ => trivial)).sub
          continuous_const)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hconst_int htsum_int]
    -- The constant term integrates to 0 because `m_j * N > 0`:
    have hzero0 : ∫ u in (-Real.pi)..Real.pi,
        Real.sin ((kleinM j : ℝ) * (z + (N : ℝ) * u)) * (1 - c ^ 2)⁻¹ = 0 := by
      rw [intervalIntegral.integral_mul_const]
      have harg : ∀ u, (kleinM j : ℝ) * (z + (N : ℝ) * u) =
          (kleinM j : ℝ) * z + (((kleinM j * N : ℕ) : ℤ) : ℝ) * u := by
        intro u; push_cast; ring
      simp_rw [harg]
      rw [integral_sin_add_int_mul]
      have hne0 : ((kleinM j * N : ℕ) : ℤ) ≠ 0 := by
        have hm : 0 < kleinM j := by have := kleinM_ge_three j; omega
        have hN_pos : 0 < N := by omega
        exact Int.natCast_ne_zero.mpr (Nat.mul_pos hm hN_pos).ne'
      simp only [hne0, ↓reduceIte, zero_mul]
    rw [hzero0, zero_add]
    have hpush : (fun u => Real.sin ((kleinM j : ℝ) * (z + (N : ℝ) * u)) *
        ∑' k : ℕ, (2 * c ^ (k + 1) / (1 - c ^ 2)) *
          Real.cos (((k + 1 : ℕ) : ℝ) * (z + (qn : ℝ) * u))) =
        fun u => ∑' k : ℕ, (2 * c ^ (k + 1) / (1 - c ^ 2)) *
          (Real.sin ((kleinM j : ℝ) * (z + (N : ℝ) * u)) *
            Real.cos (((k + 1 : ℕ) : ℝ) * (z + (qn : ℝ) * u))) := by
      funext u
      rw [← tsum_mul_left]
      congr 1; funext k; ring
    rw [hpush]
    have hgeom_c : Summable (fun k : ℕ => 2 * c ^ (k + 1) / (1 - c ^ 2)) := by
      have hg := (summable_geometric_of_lt_one (le_of_lt hc0) hc1).mul_left c
      have hrew : (fun k : ℕ => 2 * c ^ (k + 1) / (1 - c ^ 2)) =
          fun k => (2 / (1 - c ^ 2)) * (c * c ^ k) := by
        funext k; rw [pow_succ']; ring
      rw [hrew]; exact hg.mul_left _
    rw [intervalIntegral_tsum_neg_pi_pi
      (f := fun k u => (2 * c ^ (k + 1) / (1 - c ^ 2)) *
        (Real.sin ((kleinM j : ℝ) * (z + (N : ℝ) * u)) *
          Real.cos (((k + 1 : ℕ) : ℝ) * (z + (qn : ℝ) * u))))
      (fun k => continuous_const.mul ((Real.continuous_sin.comp
        (continuous_const.mul (continuous_const.add (continuous_const.mul continuous_id)))).mul
        (Real.continuous_cos.comp
          (continuous_const.mul (continuous_const.add (continuous_const.mul continuous_id))))))
      hgeom_c
      (fun k u _ => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity)]
        have h1 : |Real.sin ((kleinM j : ℝ) * (z + (N : ℝ) * u))| *
            |Real.cos (((k + 1 : ℕ) : ℝ) * (z + (qn : ℝ) * u))| ≤ 1 * 1 :=
          mul_le_mul (Real.abs_sin_le_one _) (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
        rw [mul_one] at h1
        exact mul_le_of_le_one_right (by positivity) h1)]
    -- Evaluate each term `k` using `integral_sin_mul_cos_resonance`:
    have hN_sub : N - 1 = qn := Nat.add_sub_cancel qn 1
    have hterm_eval : ∀ k : ℕ,
        ∫ u in (-Real.pi)..Real.pi, (2 * c ^ (k + 1) / (1 - c ^ 2)) *
          (Real.sin ((kleinM j : ℝ) * (z + (N : ℝ) * u)) *
            Real.cos (((k + 1 : ℕ) : ℝ) * (z + (qn : ℝ) * u))) =
        if kleinM j * N = (k + 1) * qn then
          (2 * c ^ (k + 1) / (1 - c ^ 2)) * (Real.pi * Real.sin (((kleinM j : ℤ) - ((k + 1 : ℕ) : ℤ) : ℝ) * z))
        else 0 := by
      intro k
      rw [intervalIntegral.integral_const_mul]
      have hres := integral_sin_mul_cos_resonance (kleinM j) N (k + 1)
        (by have := kleinM_ge_three j; omega) (by omega) (Nat.succ_pos k) z
      rw [hN_sub] at hres
      rw [hres]
      split_ifs <;> ring
    simp_rw [hterm_eval]
    have hcop : Nat.Coprime N qn := by
      have : Nat.Coprime (qn + 1) qn := by simp
      exact this
    by_cases hdvd : qn ∣ kleinM j
    · simp only [hdvd, ↓reduceIte]
      set qk := N * (kleinM j / qn)
      have hqk_pos : 0 < qk := Nat.mul_pos (by omega) (Nat.div_pos (Nat.le_of_dvd (by have := kleinM_ge_three j; omega) hdvd) (by omega))
      set k₀ := qk - 1
      have hk₀_eq : k₀ + 1 = qk := Nat.sub_add_cancel hqk_pos
      have huniq : ∀ k : ℕ, (kleinM j * N = (k + 1) * qn) ↔ k = k₀ := by
        intro k
        constructor
        · intro heq
          have h1 : (kleinM j / qn) * qn = kleinM j := Nat.div_mul_cancel hdvd
          have h2 : (kleinM j / qn) * N * qn = (k + 1) * qn := by
            calc (kleinM j / qn) * N * qn = (kleinM j / qn) * qn * N := by ring
              _ = kleinM j * N := by rw [h1]
              _ = (k + 1) * qn := heq
          have h3 : (kleinM j / qn) * N = k + 1 := Nat.eq_of_mul_eq_mul_right (by omega) h2
          have h4 : k + 1 = qk := by dsimp only [qk]; linarith
          omega
        · rintro rfl
          rw [hk₀_eq]
          have h1 : (kleinM j / qn) * qn = kleinM j := Nat.div_mul_cancel hdvd
          calc kleinM j * N = (kleinM j / qn) * qn * N := by rw [h1]
            _ = N * (kleinM j / qn) * qn := by ring
      simp_rw [huniq]
      rw [tsum_ite_eq, hk₀_eq]
      have hdiff_z : ((kleinM j : ℤ) - (qk : ℤ) : ℝ) = -((kleinM j / qn : ℕ) : ℝ) := by
        have h1 : (kleinM j / qn) * qn = kleinM j := Nat.div_mul_cancel hdvd
        have h2 : qk = (qn + 1) * (kleinM j / qn) := rfl
        have h3 : (kleinM j : ℝ) = ((kleinM j / qn : ℕ) : ℝ) * (qn : ℝ) := by exact_mod_cast h1.symm
        have h4 : (qk : ℝ) = ((qn : ℝ) + 1) * ((kleinM j / qn : ℕ) : ℝ) := by exact_mod_cast h2
        push_cast; linarith
      rw [hdiff_z, neg_mul, Real.sin_neg]
      ring
    · simp only [hdvd, ↓reduceIte]
      have hnone : ∀ k : ℕ, ¬ (kleinM j * N = (k + 1) * qn) := by
        intro k heq
        have h1 : qn ∣ kleinM j * N := ⟨k + 1, by linarith⟩
        exact hdvd (hcop.symm.dvd_of_dvd_mul_right h1)
      simp only [hnone, ↓reduceIte, tsum_zero]
  -- Step 3: For `j < n₀`, `qn` does NOT divide `kleinM j = (j + 1) * kleinPrime j`!
  -- Because `j + 1 < n₀ + 1 < kleinPrime n₀ = qn` and `kleinPrime j < kleinPrime n₀ = qn`!
  have hno_small : ∀ j : ℕ, j < n₀ → ¬ (qn ∣ kleinM j) := by
    intro j hj hdiv
    rcases hqn_prime.dvd_mul.mp hdiv with h1 | h2
    · have hle := Nat.le_of_dvd (Nat.succ_pos j) h1
      have hgt := kleinPrime_gt n₀
      omega
    · have hle := Nat.le_of_dvd (by have := kleinPrime_ge_three j; omega) h2
      have hlt := kleinPrime_strictMono hj
      omega
  -- Assemble the sum from `hswap1` and `hsingle`:
  rw [hswap1]
  simp_rw [hsingle]
  -- Split out `j = n₀` from `j > n₀`:
  have hterm_summable : Summable (fun j : ℕ =>
      kleinB j * if qn ∣ kleinM j then
        -(2 * Real.pi / (1 - c ^ 2)) * c ^ (N * (kleinM j / qn)) *
          Real.sin (((kleinM j / qn : ℕ) : ℝ) * z)
      else 0) := by
    refine Summable.of_norm_bounded (g := fun j => (2 * Real.pi / (1 - c ^ 2)) * (kleinB j * (kleinM j : ℝ) ^ 0))
      ((summable_kleinB_mul_pow 0).mul_left _) fun j => ?_
    split_ifs
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (kleinB_pos j),
        abs_of_pos (by positivity : 0 < 2 * Real.pi / (1 - c ^ 2)), abs_of_pos (pow_pos hc0 _),
        pow_zero, mul_one]
      have hc_pow : c ^ (N * (kleinM j / qn)) ≤ 1 := pow_le_one₀ (le_of_lt hc0) (le_of_lt hc1)
      have hsin : |Real.sin (((kleinM j / qn : ℕ) : ℝ) * z)| ≤ 1 := Real.abs_sin_le_one _
      have hprod : c ^ (N * (kleinM j / qn)) * |Real.sin (((kleinM j / qn : ℕ) : ℝ) * z)| ≤ 1 := by
        simpa using mul_le_mul hc_pow hsin (abs_nonneg _) zero_le_one
      have hpos_coeff : 0 ≤ kleinB j * (2 * Real.pi / (1 - c ^ 2)) :=
        mul_nonneg (le_of_lt (kleinB_pos j)) (by positivity)
      calc kleinB j * (2 * Real.pi / (1 - c ^ 2) * c ^ (N * (kleinM j / qn)) *
              |Real.sin (((kleinM j / qn : ℕ) : ℝ) * z)|)
          = (kleinB j * (2 * Real.pi / (1 - c ^ 2))) *
              (c ^ (N * (kleinM j / qn)) * |Real.sin (((kleinM j / qn : ℕ) : ℝ) * z)|) := by ring
        _ ≤ (kleinB j * (2 * Real.pi / (1 - c ^ 2))) * 1 :=
            mul_le_mul_of_nonneg_left hprod hpos_coeff
        _ = 2 * Real.pi / (1 - c ^ 2) * kleinB j := by ring
    · rw [mul_zero, norm_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (le_of_lt (kleinB_pos j)) (by positivity))
  -- Split `tsum` into `j = n₀` and `j ≠ n₀`:
  have hsplit := hterm_summable.tsum_eq_add_tsum_ite n₀
  rw [hsplit, mul_add]
  have hn₀_dvd : qn ∣ kleinM n₀ := dvd_mul_left qn (n₀ + 1)
  have hn₀_div : kleinM n₀ / qn = n₀ + 1 := Nat.mul_div_cancel (n₀ + 1) (by omega)
  have hmain : 2 * (kleinB n₀ * (if qn ∣ kleinM n₀ then
      -(2 * Real.pi / (1 - c ^ 2)) * c ^ (N * (kleinM n₀ / qn)) *
        Real.sin (((kleinM n₀ / qn : ℕ) : ℝ) * z)
      else 0)) =
      -(4 * Real.pi * kleinB n₀ * c ^ ((n₀ + 1) * N) / (1 - c ^ 2)) *
        Real.sin (((n₀ + 1 : ℕ) : ℝ) * z) := by
    simp only [hn₀_dvd, ↓reduceIte, hn₀_div, mul_comm N (n₀ + 1)]; ring
  rw [hmain]
  have htail : 2 * ∑' j : ℕ, (if j = n₀ then 0 else
      kleinB j * if qn ∣ kleinM j then
        -(2 * Real.pi / (1 - c ^ 2)) * c ^ (N * (kleinM j / qn)) *
          Real.sin (((kleinM j / qn : ℕ) : ℝ) * z)
      else 0) =
      -(4 * Real.pi * kleinB n₀ * c ^ ((n₀ + 1) * N) / (1 - c ^ 2)) * kleinErr c n₀ z := by
    unfold kleinErr
    rw [← tsum_mul_left, ← tsum_mul_left]
    congr 1; funext j
    by_cases hj : j = n₀
    · subst hj; simp
    · by_cases hlt : n₀ < j
      · by_cases hd : qn ∣ kleinM j
        · have hcond : n₀ < j ∧ kleinPrime n₀ ∣ kleinM j := ⟨hlt, hd⟩
          simp only [hj, hd, hcond, ↓reduceIte]
          have hge : n₀ + 1 ≤ kleinM j / qn := by
            have h1 : kleinM n₀ < kleinM j := kleinM_strictMono hlt
            have h2 : (n₀ + 1) * qn < (kleinM j / qn) * qn := by
              rwa [Nat.div_mul_cancel hd]
            exact le_of_lt (Nat.lt_of_mul_lt_mul_right h2)
          have hexp : N * (kleinM j / qn) = (n₀ + 1) * N + N * (kleinM j / qn - (n₀ + 1)) := by
            have : kleinM j / qn = (n₀ + 1) + (kleinM j / qn - (n₀ + 1)) := (Nat.add_sub_of_le hge).symm
            conv_lhs => rw [this]
            ring
          rw [hexp, pow_add]
          have hbn : kleinB n₀ ≠ 0 := ne_of_gt (kleinB_pos n₀)
          dsimp only [qn, N] at hexp ⊢
          simp only [and_self, ↓reduceIte]
          field_simp [hbn, ne_of_gt h1c2_pos]
          ring
        · have hcond : ¬ (n₀ < j ∧ kleinPrime n₀ ∣ kleinM j) := fun h => hd h.2
          simp only [hj, hd, hcond, ↓reduceIte]; ring
      · have hle : j < n₀ := lt_of_le_of_ne (le_of_not_gt hlt) hj
        have hcond : ¬ (n₀ < j ∧ kleinPrime n₀ ∣ kleinM j) := fun h => hlt h.1
        simp only [hj, hno_small j hle, hcond, ↓reduceIte]; ring
  rw [htail]
  ring

/-! ## 5. Exponential tail bound (`< 1/4`) and exact `2n` simple zeros -/

/-- Numerical bound: `∑_{r ≥ 0} (3 + r) * exp (-6 * (r + 1)) < 1 / 4`. -/
lemma exp_tail_sum_lt_quarter :
    Summable (fun r : ℕ => ((3 + r : ℕ) : ℝ) * Real.exp (-6 * ((r + 1 : ℕ) : ℝ))) ∧
    ∑' r : ℕ, ((3 + r : ℕ) : ℝ) * Real.exp (-6 * ((r + 1 : ℕ) : ℝ)) < 1 / 4 := by
  set q := Real.exp (-6)
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_le : q ≤ 1 / 100 := by
    have h1 : (100 : ℝ) ≤ Real.exp 6 := by
      -- `exp 6 = (exp 1)^6`, and `exp 1 ≥ 1 + 1 + 1/2 = 5/2` (from `sum_le_exp_of_nonneg`),
      -- so `(5/2)^6 = 15625 / 64 > 244 > 100`!
      have he1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
        have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
        simp [Finset.sum_range_succ, Nat.factorial] at h
        linarith
      have he6 : Real.exp 6 = (Real.exp 1) ^ 6 := by
        rw [← Real.exp_natCast_mul]; norm_num
      rw [he6]
      have hpow : ((5 / 2 : ℝ) ^ 6) ≤ (Real.exp 1) ^ 6 := by gcongr
      norm_num at hpow
      linarith
    have hinv : Real.exp (-6) = (Real.exp 6)⁻¹ := Real.exp_neg 6
    dsimp only [q]
    rw [hinv]
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 100) h1
    linarith
  have hq_lt1 : q < 1 := by linarith
  -- Bound `(3 + r) * q^(r + 1) ≤ 3 * (2 * q)^(r + 1)` since `3 + r ≤ 3 * 2^r` for all `r : ℕ`!
  have h2q_lt1 : 2 * q < 1 := by linarith
  have hdom : Summable (fun r : ℕ => 3 * (2 * q) ^ (r + 1)) := by
    have hg := (summable_geometric_of_lt_one (by positivity) h2q_lt1).mul_left (3 * (2 * q))
    convert hg using 1; funext r; rw [pow_succ']; ring
  have hle : ∀ r : ℕ, ((3 + r : ℕ) : ℝ) * Real.exp (-6 * ((r + 1 : ℕ) : ℝ)) ≤ 3 * (2 * q) ^ (r + 1) := by
    intro r
    have hexp : Real.exp (-6 * ((r + 1 : ℕ) : ℝ)) = q ^ (r + 1) := by
      dsimp only [q]; rw [← Real.exp_natCast_mul]; congr 1; ring
    rw [hexp, mul_pow]
    have h2r_all : ∀ m : ℕ, 3 + m ≤ 3 * 2 ^ (m + 1) := by
      intro m
      induction m with
      | zero => omega
      | succ k ih =>
        have h1 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
        have h2 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
        omega
    have h2r : 3 + r ≤ 3 * 2 ^ (r + 1) := h2r_all r
    have h2rR : ((3 + r : ℕ) : ℝ) ≤ 3 * (2 : ℝ) ^ (r + 1) := by exact_mod_cast h2r
    nlinarith [pow_pos hq_pos (r + 1)]
  have hsum : Summable (fun r : ℕ => ((3 + r : ℕ) : ℝ) * Real.exp (-6 * ((r + 1 : ℕ) : ℝ))) :=
    Summable.of_nonneg_of_le (fun r => mul_nonneg (Nat.cast_nonneg _) (le_of_lt (Real.exp_pos _)))
      hle hdom
  refine ⟨hsum, ?_⟩
  have htsum_le := hsum.tsum_le_tsum hle hdom
  have hdom_val : ∑' r : ℕ, 3 * (2 * q) ^ (r + 1) = 3 * (2 * q) / (1 - 2 * q) := by
    have hrew : (fun r : ℕ => 3 * (2 * q) ^ (r + 1)) = fun r => (3 * (2 * q)) * (2 * q) ^ r := by
      funext r; rw [pow_succ']; ring
    rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) h2q_lt1, div_eq_mul_inv]
  rw [hdom_val] at htsum_le
  have hsmall : 3 * (2 * q) / (1 - 2 * q) < 1 / 4 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  linarith

/-- Exponential tail estimate (§2.1): `kleinErr c n₀` is differentiable, and
`|kleinErr c n₀ z| + |deriv (kleinErr c n₀) z| / (n₀ + 1) < 1 / 4` uniformly for all `z ∈ ℝ`. -/
theorem kleinErr_norm_and_deriv_bound {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (n₀ : ℕ) :
    (∀ z, |kleinErr c n₀ z| + |deriv (kleinErr c n₀) z| / ((n₀ + 1 : ℕ) : ℝ) < 1 / 4) ∧
    Differentiable ℝ (kleinErr c n₀) := by
  set qn := kleinPrime n₀
  set N := qn + 1
  have hqn_pos : 0 < qn := by have := kleinPrime_ge_three n₀; omega
  have hn_pos : (0 : ℝ) < ((n₀ + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n₀)
  -- For every `j > n₀` with `qn ∣ kleinM j`, set `r = kleinM j - kleinM n₀ - 1 : ℕ` (so `r + 1 = kleinM j - kleinM n₀ ≥ 1`).
  -- Show `kleinB j / kleinB n₀ ≤ exp (-6 * (r + 1))` and `(kleinM j / qn) / (n₀ + 1) ≤ 2 + r`!
  let coeff (j : ℕ) : ℝ :=
    if n₀ < j ∧ qn ∣ kleinM j then
      (kleinB j / kleinB n₀) * c ^ (N * (kleinM j / qn - (n₀ + 1)))
    else 0
  have hcoeff_nn : ∀ j, 0 ≤ coeff j := by
    intro j; dsimp only [coeff]
    split_ifs
    · exact mul_nonneg (div_nonneg (le_of_lt (kleinB_pos j)) (le_of_lt (kleinB_pos n₀)))
        (pow_nonneg (le_of_lt hc0) _)
    · exact le_rfl
  have hcoeff_bound : ∀ j : ℕ, n₀ < j → qn ∣ kleinM j →
      coeff j * (1 + ((kleinM j / qn : ℕ) : ℝ) / ((n₀ + 1 : ℕ) : ℝ)) ≤
        ((3 + (kleinM j - kleinM n₀ - 1) : ℕ) : ℝ) *
          Real.exp (-6 * (((kleinM j - kleinM n₀ - 1) + 1 : ℕ) : ℝ)) := by
    intro j hlt hdvd
    have hm_lt : kleinM n₀ < kleinM j := kleinM_strictMono hlt
    have hm_ge3 : 3 ≤ kleinM n₀ := kleinM_ge_three n₀
    set r := kleinM j - kleinM n₀ - 1
    have hr1 : r + 1 = kleinM j - kleinM n₀ := by omega
    have hratio_exp : kleinB j / kleinB n₀ ≤ Real.exp (-6 * ((r + 1 : ℕ) : ℝ)) := by
      unfold kleinB
      rw [← Real.exp_sub]
      apply Real.exp_le_exp.mpr
      have hm_eq : (kleinM j : ℝ) = (kleinM n₀ : ℝ) + ((r + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show kleinM j = kleinM n₀ + (r + 1) by omega)
      have hm3R : (3 : ℝ) ≤ (kleinM n₀ : ℝ) := by exact_mod_cast hm_ge3
      have hr1R : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos r)
      nlinarith
    have hc_le1 : c ^ (N * (kleinM j / qn - (n₀ + 1))) ≤ 1 :=
      pow_le_one₀ (le_of_lt hc0) (le_of_lt hc1)
    have hcoeff_le : coeff j ≤ Real.exp (-6 * ((r + 1 : ℕ) : ℝ)) := by
      dsimp only [coeff]
      simp only [hlt, hdvd, and_self, ↓reduceIte]
      calc (kleinB j / kleinB n₀) * c ^ (N * (kleinM j / qn - (n₀ + 1)))
          ≤ (kleinB j / kleinB n₀) * 1 :=
            mul_le_mul_of_nonneg_left hc_le1 (div_nonneg (le_of_lt (kleinB_pos j)) (le_of_lt (kleinB_pos n₀)))
        _ = kleinB j / kleinB n₀ := mul_one _
        _ ≤ Real.exp (-6 * ((r + 1 : ℕ) : ℝ)) := hratio_exp
    -- `(kleinM j / qn) / (n₀ + 1) = kleinM j / kleinM n₀ = 1 + (r + 1) / kleinM n₀ ≤ 2 + r`:
    have hfreq_le : 1 + ((kleinM j / qn : ℕ) : ℝ) / ((n₀ + 1 : ℕ) : ℝ) ≤ ((3 + r : ℕ) : ℝ) := by
      have hdiv_eq : ((kleinM j / qn : ℕ) : ℝ) * (qn : ℝ) = (kleinM j : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have hmn_eq : (kleinM n₀ : ℝ) = ((n₀ + 1 : ℕ) : ℝ) * (qn : ℝ) := by
        unfold kleinM; push_cast; ring
      have hmn_ge1 : (1 : ℝ) ≤ (kleinM n₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ kleinM n₀)
      have hqn_ne : (qn : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hfrac : ((kleinM j / qn : ℕ) : ℝ) / ((n₀ + 1 : ℕ) : ℝ) =
          (kleinM j : ℝ) / (kleinM n₀ : ℝ) := by
        rw [hmn_eq, ← hdiv_eq]
        field_simp [hqn_ne, ne_of_gt hn_pos]
      rw [hfrac]
      have hmj_eq : (kleinM j : ℝ) = (kleinM n₀ : ℝ) + ((r + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show kleinM j = kleinM n₀ + (r + 1) by omega)
      rw [hmj_eq, add_div, div_self (by linarith)]
      have hdiv_le : ((r + 1 : ℕ) : ℝ) / (kleinM n₀ : ℝ) ≤ ((r + 1 : ℕ) : ℝ) :=
        div_le_self (Nat.cast_nonneg _) hmn_ge1
      push_cast at hdiv_le ⊢
      linarith
    rw [mul_comm (((3 + r : ℕ) : ℝ))]
    exact mul_le_mul hcoeff_le hfreq_le (by positivity) (le_of_lt (Real.exp_pos _))
  -- Inject `{j | n₀ < j ∧ qn ∣ kleinM j}` into `ℕ` via `j ↦ kleinM j - kleinM n₀ - 1`:
  let φ : ℕ → ℕ := fun j => kleinM j - kleinM n₀ - 1
  have hφ_inj : Set.InjOn φ {j : ℕ | n₀ < j} := by
    intro j₁ hj₁ j₂ hj₂ hEq
    have h1 : kleinM n₀ < kleinM j₁ := kleinM_strictMono hj₁
    have h2 : kleinM n₀ < kleinM j₂ := kleinM_strictMono hj₂
    have hm_eq : kleinM j₁ = kleinM j₂ := by dsimp only [φ] at hEq; omega
    exact kleinM_strictMono.injective hm_eq
  -- Summability of `coeff j` and `coeff j * (kleinM j / qn)` (from `summable_kleinB_mul_pow 1`):
  have hsum_coeff1 : Summable (fun j : ℕ => coeff j * ((kleinM j / qn : ℕ) : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun j => mul_nonneg (hcoeff_nn j) (Nat.cast_nonneg _))
      (fun j => ?_) ((summable_kleinB_mul_pow 1).mul_left ((kleinB n₀)⁻¹))
    dsimp only [coeff]
    split_ifs with h
    · have hdiv_le : ((kleinM j / qn : ℕ) : ℝ) ≤ (kleinM j : ℝ) := by
        exact_mod_cast Nat.div_le_self (kleinM j) qn
      have hc_le1 : c ^ (N * (kleinM j / qn - (n₀ + 1))) ≤ 1 :=
        pow_le_one₀ (le_of_lt hc0) (le_of_lt hc1)
      rw [pow_one, div_eq_inv_mul]
      calc (kleinB n₀)⁻¹ * kleinB j * c ^ (N * (kleinM j / qn - (n₀ + 1))) * ((kleinM j / qn : ℕ) : ℝ)
          ≤ (kleinB n₀)⁻¹ * kleinB j * 1 * (kleinM j : ℝ) := by
            have h1 : (kleinB n₀)⁻¹ * kleinB j * c ^ (N * (kleinM j / qn - (n₀ + 1))) ≤
                (kleinB n₀)⁻¹ * kleinB j * 1 :=
              mul_le_mul_of_nonneg_left hc_le1 (mul_nonneg (inv_nonneg.mpr (le_of_lt (kleinB_pos n₀))) (le_of_lt (kleinB_pos j)))
            exact mul_le_mul h1 hdiv_le (Nat.cast_nonneg _)
              (mul_nonneg (mul_nonneg (inv_nonneg.mpr (le_of_lt (kleinB_pos n₀))) (le_of_lt (kleinB_pos j))) zero_le_one)
        _ = (kleinB n₀)⁻¹ * (kleinB j * (kleinM j : ℝ)) := by ring
    · rw [zero_mul]
      exact mul_nonneg (inv_nonneg.mpr (le_of_lt (kleinB_pos n₀)))
        (mul_nonneg (le_of_lt (kleinB_pos j)) (by positivity))
  have hsum_coeff0 : Summable coeff := by
    refine Summable.of_nonneg_of_le hcoeff_nn (fun j => ?_)
      ((summable_kleinB_mul_pow 0).mul_left (kleinB n₀)⁻¹)
    dsimp only [coeff]
    split_ifs with h
    · have hc_le1 : c ^ (N * (kleinM j / qn - (n₀ + 1))) ≤ 1 :=
        pow_le_one₀ (le_of_lt hc0) (le_of_lt hc1)
      rw [pow_zero, mul_one, div_eq_inv_mul]
      exact mul_le_of_le_one_right
        (mul_nonneg (inv_nonneg.mpr (le_of_lt (kleinB_pos n₀))) (le_of_lt (kleinB_pos j))) hc_le1
    · exact mul_nonneg (inv_nonneg.mpr (le_of_lt (kleinB_pos n₀)))
        (mul_nonneg (le_of_lt (kleinB_pos j)) (by positivity))
  -- Term-by-term derivative of `kleinErr c n₀`:
  have hErr_hasDeriv : ∀ z : ℝ,
      HasDerivAt (kleinErr c n₀)
        (∑' j : ℕ, coeff j * ((kleinM j / qn : ℕ) : ℝ) *
          Real.cos (((kleinM j / qn : ℕ) : ℝ) * z)) z := by
    intro z
    have hrew : kleinErr c n₀ = fun t => ∑' j : ℕ, coeff j * Real.sin (((kleinM j / qn : ℕ) : ℝ) * t) := by
      funext t; unfold kleinErr; congr 1; funext j; dsimp only [coeff]; split_ifs <;> ring
    rw [hrew]
    refine hasDerivAt_tsum (y₀ := (0 : ℝ))
      (g := fun j t => coeff j * Real.sin (((kleinM j / qn : ℕ) : ℝ) * t))
      (g' := fun j t => coeff j * ((kleinM j / qn : ℕ) : ℝ) * Real.cos (((kleinM j / qn : ℕ) : ℝ) * t))
      hsum_coeff1 (fun j t => ?_) (fun j t => ?_) ?_ z
    · have h1 : HasDerivAt (fun s => Real.sin (((kleinM j / qn : ℕ) : ℝ) * s))
          (Real.cos (((kleinM j / qn : ℕ) : ℝ) * t) * ((kleinM j / qn : ℕ) : ℝ)) t :=
        (Real.hasDerivAt_sin _).comp t (by simpa using (hasDerivAt_id t).const_mul ((kleinM j / qn : ℕ) : ℝ))
      convert h1.const_mul (coeff j) using 1; ring
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hcoeff_nn j),
        abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_of_le_one_right (mul_nonneg (hcoeff_nn j) (Nat.cast_nonneg _)) (Real.abs_cos_le_one _)
    · refine Summable.of_norm_bounded hsum_coeff0 fun j => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hcoeff_nn j)]
      exact mul_le_of_le_one_right (hcoeff_nn j) (Real.abs_sin_le_one _)
  refine ⟨fun z => ?_, fun z => (hErr_hasDeriv z).differentiableAt⟩
  have hsum_comb : Summable (fun j : ℕ => coeff j * (1 + ((kleinM j / qn : ℕ) : ℝ) / ((n₀ + 1 : ℕ) : ℝ))) := by
    have h1 := hsum_coeff0.add (hsum_coeff1.div_const ((n₀ + 1 : ℕ) : ℝ))
    convert h1 using 1; funext j; ring
  have hErr_le : |kleinErr c n₀ z| ≤ ∑' j : ℕ, coeff j := by
    have hrew : kleinErr c n₀ z = ∑' j : ℕ, coeff j * Real.sin (((kleinM j / qn : ℕ) : ℝ) * z) := by
      unfold kleinErr; congr 1; funext j; dsimp only [coeff]; split_ifs <;> ring
    rw [hrew]
    have hs : Summable (fun j : ℕ => coeff j * Real.sin (((kleinM j / qn : ℕ) : ℝ) * z)) :=
      Summable.of_norm_bounded hsum_coeff0 fun j => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hcoeff_nn j)]
        exact mul_le_of_le_one_right (hcoeff_nn j) (Real.abs_sin_le_one _)
    calc |∑' j, coeff j * Real.sin (((kleinM j / qn : ℕ) : ℝ) * z)|
        ≤ ∑' j, ‖coeff j * Real.sin (((kleinM j / qn : ℕ) : ℝ) * z)‖ := norm_tsum_le_tsum_norm hs.norm
      _ ≤ ∑' j, coeff j := hs.norm.tsum_le_tsum (fun j => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hcoeff_nn j)]
          exact mul_le_of_le_one_right (hcoeff_nn j) (Real.abs_sin_le_one _)) hsum_coeff0
  have hDeriv_le : |deriv (kleinErr c n₀) z| / ((n₀ + 1 : ℕ) : ℝ) ≤
      ∑' j : ℕ, coeff j * ((kleinM j / qn : ℕ) : ℝ) / ((n₀ + 1 : ℕ) : ℝ) := by
    rw [(hErr_hasDeriv z).deriv]
    have hs : Summable (fun j : ℕ => coeff j * ((kleinM j / qn : ℕ) : ℝ) *
        Real.cos (((kleinM j / qn : ℕ) : ℝ) * z)) :=
      Summable.of_norm_bounded hsum_coeff1 fun j => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hcoeff_nn j),
          abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_of_le_one_right (mul_nonneg (hcoeff_nn j) (Nat.cast_nonneg _)) (Real.abs_cos_le_one _)
    have h1 : |∑' j, coeff j * ((kleinM j / qn : ℕ) : ℝ) *
        Real.cos (((kleinM j / qn : ℕ) : ℝ) * z)| ≤ ∑' j, coeff j * ((kleinM j / qn : ℕ) : ℝ) :=
      le_trans (norm_tsum_le_tsum_norm hs.norm) (hs.norm.tsum_le_tsum (fun j => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hcoeff_nn j),
          abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_of_le_one_right (mul_nonneg (hcoeff_nn j) (Nat.cast_nonneg _)) (Real.abs_cos_le_one _))
        hsum_coeff1)
    rw [tsum_div_const]
    exact div_le_div_of_nonneg_right h1 (le_of_lt hn_pos)
  -- Compare `∑' j, coeff j * (1 + ...)` with `∑' r, (3 + r) * exp (-6 * (r + 1))` via the injection `φ`!
  have hsum_le_tail : ∑' j : ℕ, coeff j * (1 + ((kleinM j / qn : ℕ) : ℝ) / ((n₀ + 1 : ℕ) : ℝ)) ≤
      ∑' r : ℕ, ((3 + r : ℕ) : ℝ) * Real.exp (-6 * ((r + 1 : ℕ) : ℝ)) := by
    obtain ⟨htail_sum, _⟩ := exp_tail_sum_lt_quarter
    -- Every finite partial sum over `s : Finset ℕ` is bounded by the tail sum!
    refine hsum_comb.tsum_le_of_sum_le fun s => ?_
    let s' := s.filter (fun j => n₀ < j ∧ qn ∣ kleinM j)
    have hfilt : ∑ j ∈ s, coeff j * (1 + ((kleinM j / qn : ℕ) : ℝ) / ((n₀ + 1 : ℕ) : ℝ)) =
        ∑ j ∈ s', coeff j * (1 + ((kleinM j / qn : ℕ) : ℝ) / ((n₀ + 1 : ℕ) : ℝ)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : n₀ < j ∧ qn ∣ kleinM j
      · simp [h]
      · simp [coeff, h]
    rw [hfilt]
    calc ∑ j ∈ s', coeff j * (1 + ((kleinM j / qn : ℕ) : ℝ) / ((n₀ + 1 : ℕ) : ℝ))
        ≤ ∑ j ∈ s', ((3 + φ j : ℕ) : ℝ) * Real.exp (-6 * ((φ j + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj' := (Finset.mem_filter.mp hj).2
          exact hcoeff_bound j hj'.1 hj'.2
      _ = ∑ r ∈ s'.image φ, ((3 + r : ℕ) : ℝ) * Real.exp (-6 * ((r + 1 : ℕ) : ℝ)) := by
          rw [Finset.sum_image]
          intro j₁ hj₁ j₂ hj₂ hEq
          exact hφ_inj (Finset.mem_filter.mp hj₁).2.1 (Finset.mem_filter.mp hj₂).2.1 hEq
      _ ≤ ∑' r : ℕ, ((3 + r : ℕ) : ℝ) * Real.exp (-6 * ((r + 1 : ℕ) : ℝ)) :=
          htail_sum.sum_le_tsum (s'.image φ) (fun r _ => mul_nonneg (Nat.cast_nonneg _) (le_of_lt (Real.exp_pos _)))
  have hadd_sum : (∑' j : ℕ, coeff j) + (∑' j : ℕ, coeff j * ((kleinM j / qn : ℕ) : ℝ) / ((n₀ + 1 : ℕ) : ℝ)) =
      ∑' j : ℕ, coeff j * (1 + ((kleinM j / qn : ℕ) : ℝ) / ((n₀ + 1 : ℕ) : ℝ)) := by
    rw [← hsum_coeff0.tsum_add (hsum_coeff1.div_const _)]
    congr 1; funext j; ring
  linarith [exp_tail_sum_lt_quarter.2]

/-- Exact `2n` simple zeros and `C¹`-stability (§2.1):
any `2π`-periodic `C¹` function `g` within `1/8` in `C¹` of `sin((n₀ + 1) z) + kleinErr c n₀ z`
has **exact** `2 * (n₀ + 1)` zeros in `[0, 2π)`, all simple (`deriv g z ≠ 0`). -/
theorem exact_two_n_simple_zeros {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (n₀ : ℕ)
    {g : ℝ → ℝ} (hg_diff : Differentiable ℝ g)
    (hg_per : ∀ z, g (z + 2 * Real.pi) = g z)
    (hclose : ∀ z,
      |g z - (Real.sin (((n₀ + 1 : ℕ) : ℝ) * z) + kleinErr c n₀ z)| +
      |deriv g z - (((n₀ + 1 : ℕ) : ℝ) * Real.cos (((n₀ + 1 : ℕ) : ℝ) * z) +
        deriv (kleinErr c n₀) z)| / ((n₀ + 1 : ℕ) : ℝ) < 1 / 8) :
    {z ∈ Ico (0 : ℝ) (2 * Real.pi) | g z = 0}.encard = (2 * (n₀ + 1) : ℕ∞) ∧
    ∀ z, g z = 0 → deriv g z ≠ 0 := by
  set n : ℕ := n₀ + 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n₀)
  have herr := (kleinErr_norm_and_deriv_bound hc0 hc1 n₀).1
  -- Combined perturbation from `sin (n * z)` is strictly `< 3 / 8` everywhere!
  have hdev : ∀ z : ℝ,
      |g z - Real.sin ((n : ℝ) * z)| +
      |deriv g z - (n : ℝ) * Real.cos ((n : ℝ) * z)| / (n : ℝ) < 3 / 8 := by
    intro z
    have h1 := hclose z
    have h2 := herr z
    have htri1 : |g z - Real.sin ((n : ℝ) * z)| ≤
        |g z - (Real.sin ((n : ℝ) * z) + kleinErr c n₀ z)| + |kleinErr c n₀ z| := by
      have : g z - Real.sin ((n : ℝ) * z) =
          (g z - (Real.sin ((n : ℝ) * z) + kleinErr c n₀ z)) + kleinErr c n₀ z := by ring
      rw [this]; exact abs_add_le _ _
    have htri2 : |deriv g z - (n : ℝ) * Real.cos ((n : ℝ) * z)| / (n : ℝ) ≤
        |deriv g z - ((n : ℝ) * Real.cos ((n : ℝ) * z) + deriv (kleinErr c n₀) z)| / (n : ℝ) +
          |deriv (kleinErr c n₀) z| / (n : ℝ) := by
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ (le_of_lt hn_pos)
      have : deriv g z - (n : ℝ) * Real.cos ((n : ℝ) * z) =
          (deriv g z - ((n : ℝ) * Real.cos ((n : ℝ) * z) + deriv (kleinErr c n₀) z)) +
            deriv (kleinErr c n₀) z := by ring
      rw [this]; exact abs_add_le _ _
    linarith
  have hsqrt2 : (3 / 8 : ℝ) < Real.sqrt 2 / 2 := by
    have : (3 / 4 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  -- Every zero `z` of `g` satisfies `|sin (n * z)| < 3 / 8`, hence `|cos (n * z)| > 1 / 2 > 3 / 8`,
  -- which IMMEDIATELY gives `deriv g z ≠ 0`!
  have hsimple : ∀ z : ℝ, g z = 0 → deriv g z ≠ 0 := by
    intro z hz hdz
    have hdz' := hdev z
    rw [hz, hdz, zero_sub, zero_sub, abs_neg, abs_neg, abs_mul, abs_of_pos hn_pos,
      mul_div_cancel_left₀ _ (ne_of_gt hn_pos)] at hdz'
    have hsc := Real.sin_sq_add_cos_sq ((n : ℝ) * z)
    have hsin_lt : |Real.sin ((n : ℝ) * z)| < 3 / 8 := by linarith [abs_nonneg (Real.cos ((n : ℝ) * z))]
    have hcos_lt : |Real.cos ((n : ℝ) * z)| < 3 / 8 := by linarith [abs_nonneg (Real.sin ((n : ℝ) * z))]
    have hsin_sq : Real.sin ((n : ℝ) * z) ^ 2 < (3 / 8) ^ 2 := by
      rw [← sq_abs]; exact sq_lt_sq' (by linarith [abs_nonneg (Real.sin ((n : ℝ) * z))]) hsin_lt
    have hcos_sq : Real.cos ((n : ℝ) * z) ^ 2 < (3 / 8) ^ 2 := by
      rw [← sq_abs]; exact sq_lt_sq' (by linarith [abs_nonneg (Real.cos ((n : ℝ) * z))]) hcos_lt
    nlinarith
  refine ⟨?_, hsimple⟩
  -- Work on the shifted fundamental domain `J := Ico (-π / (4 * n)) (2 * π - π / (4 * n))`,
  -- which has the exact same number of zeros of `2π`-periodic `g` as `Ico 0 (2 * π)`,
  -- and partitions cleanly into the `2 * n` monotone arcs `A_k = [kπ/n - π/(4n), kπ/n + π/(4n)]`
  -- (`k : Fin (2 * n)`) plus complementary intervals where `|sin(nz)| ≥ √2/2 > 3/8` (zero-free)!
  set δ := Real.pi / (4 * (n : ℝ))
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_pi : δ < Real.pi := by
    dsimp only [δ]; rw [div_lt_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.succ_pos n₀)
    nlinarith [Real.pi_pos]
  have hshift_card : {z ∈ Ico (0 : ℝ) (2 * Real.pi) | g z = 0}.encard =
      {z ∈ Ico (-δ) (2 * Real.pi - δ) | g z = 0}.encard := by
    let ψ : ℝ → ℝ := fun z => if z < 2 * Real.pi - δ then z else z - 2 * Real.pi
    have hψ_maps : MapsTo ψ {z ∈ Ico (0 : ℝ) (2 * Real.pi) | g z = 0}
        {z ∈ Ico (-δ) (2 * Real.pi - δ) | g z = 0} := by
      intro z ⟨⟨hz0, hz2⟩, hgz⟩
      dsimp only [ψ]
      split_ifs with hlt
      · exact ⟨⟨by linarith, hlt⟩, hgz⟩
      · push Not at hlt
        refine ⟨⟨by linarith, by linarith⟩, ?_⟩
        have hper := hg_per (z - 2 * Real.pi)
        rw [sub_add_cancel] at hper
        rw [← hper, hgz]
    have hψ_inj : Set.InjOn ψ {z ∈ Ico (0 : ℝ) (2 * Real.pi) | g z = 0} := by
      intro z₁ hz₁ z₂ hz₂ hEq
      dsimp only [ψ] at hEq
      split_ifs at hEq with h1 h2 h2 <;> linarith [hz₁.1.1, hz₁.1.2, hz₂.1.1, hz₂.1.2]
    have hψ_surj : Set.SurjOn ψ {z ∈ Ico (0 : ℝ) (2 * Real.pi) | g z = 0}
        {z ∈ Ico (-δ) (2 * Real.pi - δ) | g z = 0} := by
      intro w ⟨⟨hw1, hw2⟩, hgw⟩
      by_cases hw0 : 0 ≤ w
      · refine ⟨w, ⟨⟨hw0, by linarith⟩, hgw⟩, ?_⟩
        simp [ψ, hw2]
      · push Not at hw0
        refine ⟨w + 2 * Real.pi, ⟨⟨by linarith, by linarith⟩, by rwa [hg_per]⟩, ?_⟩
        have hnot : ¬ (w + 2 * Real.pi < 2 * Real.pi - δ) := by linarith
        simp [ψ, hnot]
    have himg : ψ '' {z ∈ Ico (0 : ℝ) (2 * Real.pi) | g z = 0} =
        {z ∈ Ico (-δ) (2 * Real.pi - δ) | g z = 0} :=
      Set.Subset.antisymm hψ_maps.image_subset hψ_surj
    rw [← himg, hψ_inj.encard_image]
  rw [hshift_card]
  -- For each `k : Fin (2 * n)`, prove `g` has a UNIQUE zero in `Icc (k*π/n - δ) (k*π/n + δ)`
  -- (and in fact strictly inside `Ioo`):
  let arcL (k : Fin (2 * n)) : ℝ := (k.1 : ℝ) * Real.pi / (n : ℝ) - δ
  let arcR (k : Fin (2 * n)) : ℝ := (k.1 : ℝ) * Real.pi / (n : ℝ) + δ
  have harc_uniq : ∀ k : Fin (2 * n),
      ∃! z : ℝ, z ∈ Icc (arcL k) (arcR k) ∧ g z = 0 := by
    intro k
    have hsign_deriv : ∀ z ∈ Icc (arcL k) (arcR k),
        0 < (-1 : ℝ) ^ k.1 * deriv g z := by
      intro z hz
      have harg : (n : ℝ) * z = (k.1 : ℝ) * Real.pi + ((n : ℝ) * z - (k.1 : ℝ) * Real.pi) := by ring
      set θ := (n : ℝ) * z - (k.1 : ℝ) * Real.pi
      have hθ : |θ| ≤ Real.pi / 4 := by
        rw [abs_le]
        have hL : (k.1 : ℝ) * Real.pi - Real.pi / 4 ≤ (n : ℝ) * z := by
          have := mul_le_mul_of_nonneg_left hz.1 (le_of_lt hn_pos)
          dsimp only [arcL, δ] at this
          have h1 : (n : ℝ) * ((k.1 : ℝ) * Real.pi / (n : ℝ) - Real.pi / (4 * (n : ℝ))) =
              (k.1 : ℝ) * Real.pi - Real.pi / 4 := by field_simp [ne_of_gt hn_pos]
          linarith
        have hR : (n : ℝ) * z ≤ (k.1 : ℝ) * Real.pi + Real.pi / 4 := by
          have := mul_le_mul_of_nonneg_left hz.2 (le_of_lt hn_pos)
          dsimp only [arcR, δ] at this
          have h1 : (n : ℝ) * ((k.1 : ℝ) * Real.pi / (n : ℝ) + Real.pi / (4 * (n : ℝ))) =
              (k.1 : ℝ) * Real.pi + Real.pi / 4 := by field_simp [ne_of_gt hn_pos]
          linarith
        constructor <;> linarith
      have hcos_θ : Real.sqrt 2 / 2 ≤ Real.cos θ := by
        have h1 : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
        rw [← h1, ← Real.cos_abs θ]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨abs_nonneg θ, le_trans hθ (by linarith [Real.pi_pos])⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθ
      have hcos_nz : (-1 : ℝ) ^ k.1 * Real.cos ((n : ℝ) * z) = Real.cos θ := by
        rw [harg, add_comm ((k.1 : ℝ) * Real.pi), Real.cos_add_nat_mul_pi]
        have hsq : ((-1 : ℝ) ^ k.1) * ((-1 : ℝ) ^ k.1) = 1 := by
          rw [← mul_pow]; norm_num
        calc (-1 : ℝ) ^ k.1 * ((-1 : ℝ) ^ k.1 * Real.cos θ)
            = (((-1 : ℝ) ^ k.1) * ((-1 : ℝ) ^ k.1)) * Real.cos θ := by ring
          _ = Real.cos θ := by rw [hsq, one_mul]
      have hdevz := hdev z
      have hd_lt : |deriv g z - (n : ℝ) * Real.cos ((n : ℝ) * z)| / (n : ℝ) < 3 / 8 :=
        lt_of_le_of_lt (le_add_of_nonneg_left (abs_nonneg _)) hdevz
      have hd_lt' : |(-1 : ℝ) ^ k.1 * deriv g z - (n : ℝ) * Real.cos θ| < (3 / 8) * (n : ℝ) := by
        have heq : (-1 : ℝ) ^ k.1 * deriv g z - (n : ℝ) * Real.cos θ =
            (-1 : ℝ) ^ k.1 * (deriv g z - (n : ℝ) * Real.cos ((n : ℝ) * z)) := by
          rw [← hcos_nz]; ring
        rw [heq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact (div_lt_iff₀ hn_pos).mp hd_lt
      have hlow := (abs_lt.mp hd_lt').1
      nlinarith
    -- Endpoint signs of `(-1)^k * g`: negative at `arcL k`, positive at `arcR k`!
    have hL_neg : (-1 : ℝ) ^ k.1 * g (arcL k) < 0 := by
      have harg : (n : ℝ) * arcL k = -(Real.pi / 4) + (k.1 : ℝ) * Real.pi := by
        dsimp only [arcL, δ]; field_simp [ne_of_gt hn_pos]; ring
      have hsin : (-1 : ℝ) ^ k.1 * Real.sin ((n : ℝ) * arcL k) = -(Real.sqrt 2 / 2) := by
        rw [harg, Real.sin_add_nat_mul_pi, Real.sin_neg, Real.sin_pi_div_four]
        have hsq : ((-1 : ℝ) ^ k.1) * ((-1 : ℝ) ^ k.1) = 1 := by rw [← mul_pow]; norm_num
        calc (-1 : ℝ) ^ k.1 * ((-1 : ℝ) ^ k.1 * -(Real.sqrt 2 / 2))
            = (((-1 : ℝ) ^ k.1) * ((-1 : ℝ) ^ k.1)) * (-(Real.sqrt 2 / 2)) := by ring
          _ = -(Real.sqrt 2 / 2) := by rw [hsq, one_mul]
      have hlt : |(-1 : ℝ) ^ k.1 * g (arcL k) - (-(Real.sqrt 2 / 2))| < 3 / 8 := by
        rw [← hsin, ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        linarith [hdev (arcL k), div_nonneg (abs_nonneg (deriv g (arcL k) - (n : ℝ) * Real.cos ((n : ℝ) * arcL k))) (le_of_lt hn_pos)]
      linarith [(abs_lt.mp hlt).2]
    have hR_pos : 0 < (-1 : ℝ) ^ k.1 * g (arcR k) := by
      have harg : (n : ℝ) * arcR k = Real.pi / 4 + (k.1 : ℝ) * Real.pi := by
        dsimp only [arcR, δ]; field_simp [ne_of_gt hn_pos]; ring
      have hsin : (-1 : ℝ) ^ k.1 * Real.sin ((n : ℝ) * arcR k) = Real.sqrt 2 / 2 := by
        rw [harg, Real.sin_add_nat_mul_pi, Real.sin_pi_div_four]
        have hsq : ((-1 : ℝ) ^ k.1) * ((-1 : ℝ) ^ k.1) = 1 := by rw [← mul_pow]; norm_num
        calc (-1 : ℝ) ^ k.1 * ((-1 : ℝ) ^ k.1 * (Real.sqrt 2 / 2))
            = (((-1 : ℝ) ^ k.1) * ((-1 : ℝ) ^ k.1)) * (Real.sqrt 2 / 2) := by ring
          _ = Real.sqrt 2 / 2 := by rw [hsq, one_mul]
      have hlt : |(-1 : ℝ) ^ k.1 * g (arcR k) - Real.sqrt 2 / 2| < 3 / 8 := by
        rw [← hsin, ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        linarith [hdev (arcR k), div_nonneg (abs_nonneg (deriv g (arcR k) - (n : ℝ) * Real.cos ((n : ℝ) * arcR k))) (le_of_lt hn_pos)]
      linarith [(abs_lt.mp hlt).1]
    -- IVT gives existence in `[arcL k, arcR k]`:
    have harc_le : arcL k ≤ arcR k := by dsimp only [arcL, arcR]; linarith
    have hcont_h : ContinuousOn (fun z => (-1 : ℝ) ^ k.1 * g z) (Icc (arcL k) (arcR k)) :=
      (continuous_const.mul hg_diff.continuous).continuousOn
    have h0_mem : (0 : ℝ) ∈ Icc ((-1 : ℝ) ^ k.1 * g (arcL k)) ((-1 : ℝ) ^ k.1 * g (arcR k)) :=
      ⟨le_of_lt hL_neg, le_of_lt hR_pos⟩
    obtain ⟨z₀, hz₀_mem, hz₀_eq⟩ := intermediate_value_Icc harc_le hcont_h h0_mem
    have hpow_ne : ((-1 : ℝ) ^ k.1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hgz₀ : g z₀ = 0 := (mul_eq_zero.mp hz₀_eq).resolve_left hpow_ne
    clear hz₀_eq
    refine ⟨z₀, ⟨hz₀_mem, hgz₀⟩, fun z₁ ⟨hz₁_mem, hgz₁⟩ => ?_⟩
    by_contra hne
    have hrolle_contra : ∀ (a b : ℝ), a ∈ Icc (arcL k) (arcR k) → b ∈ Icc (arcL k) (arcR k) →
        g a = 0 → g b = 0 → a < b → False := by
      intro a b ha hb hga hgb hab
      obtain ⟨c, hc_mem, hc_deriv⟩ := exists_deriv_eq_zero hab (hg_diff.continuous.continuousOn) (hga.trans hgb.symm)
      have hc_arc : c ∈ Icc (arcL k) (arcR k) :=
        ⟨le_trans ha.1 (le_of_lt hc_mem.1), le_trans (le_of_lt hc_mem.2) hb.2⟩
      have hpos := hsign_deriv c hc_arc
      rw [hc_deriv, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hrolle_contra z₁ z₀ hz₁_mem hz₀_mem hgz₁ hgz₀ hlt
    · exact hrolle_contra z₀ z₁ hz₀_mem hz₁_mem hgz₀ hgz₁ hgt
  -- Outside all `2n` arcs `Icc (arcL k) (arcR k)`, `g` has NO zeros in `Ico (-δ) (2π - δ)`!
  have hall_in_arcs : ∀ z ∈ Ico (-δ) (2 * Real.pi - δ), g z = 0 →
      ∃ k : Fin (2 * n), z ∈ Icc (arcL k) (arcR k) := by
    intro z hz hgz
    -- Nearest integer `k` to `n * z / π`:
    set m : ℤ := ⌊(n : ℝ) * z / Real.pi + 1 / 2⌋
    have hm_le : (m : ℝ) ≤ (n : ℝ) * z / Real.pi + 1 / 2 := Int.floor_le _
    have hm_lt : (n : ℝ) * z / Real.pi + 1 / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one _
    -- Distance from `n * z` to `m * π` is `≤ π / 2`:
    set θ := (n : ℝ) * z - (m : ℝ) * Real.pi
    have hθ_half : |θ| ≤ Real.pi / 2 := by
      rw [abs_le]
      have h1 := (le_div_iff₀ Real.pi_pos).mp (by linarith : (m : ℝ) - 1 / 2 ≤ (n : ℝ) * z / Real.pi)
      have h2 := (div_lt_iff₀ Real.pi_pos).mp (by linarith : (n : ℝ) * z / Real.pi < (m : ℝ) + 1 / 2)
      constructor <;> linarith
    -- Since `g z = 0`, `|sin (n * z)| = |sin θ| < 3 / 8 < √2 / 2 = sin (π / 4)`, so `|θ| ≤ π / 4`!
    have hsin_lt : |Real.sin θ| < Real.sqrt 2 / 2 := by
      have hsin_eq : |Real.sin ((n : ℝ) * z)| = |Real.sin θ| := by
        have hrew : (n : ℝ) * z = θ + (m : ℝ) * Real.pi := by dsimp only [θ]; ring
        rw [hrew, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
      have hdevz := hdev z
      rw [hgz, zero_sub, abs_neg] at hdevz
      have h1 : |Real.sin ((n : ℝ) * z)| < 3 / 8 :=
        lt_of_le_of_lt (le_add_of_nonneg_right (div_nonneg (abs_nonneg _) (le_of_lt hn_pos))) hdevz
      rw [hsin_eq] at h1
      linarith
    have hθ_quarter : |θ| ≤ Real.pi / 4 := by
      by_contra hgt
      push Not at hgt
      have hsin_ge : Real.sqrt 2 / 2 ≤ |Real.sin θ| := by
        have hsin_abs : |Real.sin θ| = Real.sin |θ| := by
          rcases le_total 0 θ with h0 | h0
          · have hθ_le : θ ≤ Real.pi := by
              rw [abs_of_nonneg h0] at hθ_half; linarith [Real.pi_pos]
            rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 hθ_le)]
          · rw [abs_of_nonpos h0]
            have hneg_nn : 0 ≤ -θ := neg_nonneg.mpr h0
            have hneg_le : -θ ≤ Real.pi := by
              rw [abs_of_nonpos h0] at hθ_half; linarith [Real.pi_pos]
            have hsin_nn : 0 ≤ Real.sin (-θ) := Real.sin_nonneg_of_nonneg_of_le_pi hneg_nn hneg_le
            rw [show Real.sin θ = -Real.sin (-θ) by rw [Real.sin_neg, neg_neg], abs_neg, abs_of_nonneg hsin_nn]
        rw [hsin_abs, ← Real.sin_pi_div_four]
        exact Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨le_trans (by linarith [Real.pi_pos]) (le_of_lt hgt), hθ_half⟩ (le_of_lt hgt)
      linarith
    -- Check `0 ≤ m` and `m < 2 * n`:
    have hm_nonneg : 0 ≤ m := by
      by_contra hneg; push Not at hneg
      have hm1 : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
      have hnz_ge : -(Real.pi / 4) ≤ (n : ℝ) * z := by
        have := mul_le_mul_of_nonneg_left hz.1 (le_of_lt hn_pos)
        dsimp only [δ] at this
        have h1 : (n : ℝ) * -(Real.pi / (4 * (n : ℝ))) = -(Real.pi / 4) := by field_simp [ne_of_gt hn_pos]
        linarith
      nlinarith [(abs_le.mp hθ_quarter).2, Real.pi_pos]
    have hm_lt_2n : m < (2 * n : ℕ) := by
      by_contra hge; push Not at hge
      have hm2n : ((2 * n : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hge
      have hnz_lt : (n : ℝ) * z < (2 * (n : ℝ)) * Real.pi - Real.pi / 4 := by
        have := mul_lt_mul_of_pos_left hz.2 hn_pos
        dsimp only [δ] at this
        have h1 : (n : ℝ) * (2 * Real.pi - Real.pi / (4 * (n : ℝ))) =
            2 * (n : ℝ) * Real.pi - Real.pi / 4 := by field_simp [ne_of_gt hn_pos]
        linarith
      push_cast at hm2n
      nlinarith [(abs_le.mp hθ_quarter).1, Real.pi_pos]
    refine ⟨⟨m.toNat, by omega⟩, ?_, ?_⟩
    · have hcast : (m.toNat : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hm_nonneg
      dsimp only [arcL, δ]
      rw [hcast]
      have h1 : (m : ℝ) * Real.pi - Real.pi / 4 ≤ (n : ℝ) * z := by linarith [(abs_le.mp hθ_quarter).1]
      have := div_le_div_of_nonneg_right h1 (le_of_lt hn_pos)
      have h2 : ((m : ℝ) * Real.pi - Real.pi / 4) / (n : ℝ) = (m : ℝ) * Real.pi / (n : ℝ) - Real.pi / (4 * (n : ℝ)) := by
        field_simp [ne_of_gt hn_pos]
      have h3 : ((n : ℝ) * z) / (n : ℝ) = z := mul_div_cancel_left₀ z (ne_of_gt hn_pos)
      linarith
    · have hcast : (m.toNat : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hm_nonneg
      dsimp only [arcR, δ]
      rw [hcast]
      have h1 : (n : ℝ) * z ≤ (m : ℝ) * Real.pi + Real.pi / 4 := by linarith [(abs_le.mp hθ_quarter).2]
      have := div_le_div_of_nonneg_right h1 (le_of_lt hn_pos)
      have h2 : ((m : ℝ) * Real.pi + Real.pi / 4) / (n : ℝ) = (m : ℝ) * Real.pi / (n : ℝ) + Real.pi / (4 * (n : ℝ)) := by
        field_simp [ne_of_gt hn_pos]
      have h3 : ((n : ℝ) * z) / (n : ℝ) = z := mul_div_cancel_left₀ z (ne_of_gt hn_pos)
      linarith
  -- Bijection between `Fin (2 * n)` and `{z ∈ Ico (-δ) (2 * π - δ) | g z = 0}`!
  let zOf : Fin (2 * n) → ℝ := fun k => Classical.choose (harc_uniq k)
  have hzOf_spec : ∀ k, (zOf k ∈ Icc (arcL k) (arcR k) ∧ g (zOf k) = 0) ∧
      ∀ z, z ∈ Icc (arcL k) (arcR k) ∧ g z = 0 → z = zOf k :=
    fun k => Classical.choose_spec (harc_uniq k)
  have hzOf_mem : ∀ k : Fin (2 * n), zOf k ∈ {z ∈ Ico (-δ) (2 * Real.pi - δ) | g z = 0} := by
    intro k
    have hmem := (hzOf_spec k).1.1
    refine ⟨⟨?_, ?_⟩, (hzOf_spec k).1.2⟩
    · have h0 : -δ ≤ arcL k := by
        dsimp only [arcL]
        have : 0 ≤ (k.1 : ℝ) * Real.pi / (n : ℝ) := by positivity
        linarith
      exact le_trans h0 hmem.1
    · have h2 : arcR k < 2 * Real.pi - δ := by
        dsimp only [arcR, δ]
        have hk_le : (k.1 : ℝ) + 1 ≤ 2 * (n : ℝ) := by exact_mod_cast k.2
        have h1 : (k.1 : ℝ) * Real.pi / (n : ℝ) + Real.pi / (4 * (n : ℝ)) <
            (2 * (n : ℝ) - 1) * Real.pi / (n : ℝ) + 3 * Real.pi / (4 * (n : ℝ)) := by
          have : (k.1 : ℝ) * Real.pi / (n : ℝ) ≤ (2 * (n : ℝ) - 1) * Real.pi / (n : ℝ) := by
            apply div_le_div_of_nonneg_right _ (le_of_lt hn_pos)
            nlinarith [Real.pi_pos]
          have : Real.pi / (4 * (n : ℝ)) < 3 * Real.pi / (4 * (n : ℝ)) := by
            apply div_lt_div_of_pos_right _ (by positivity)
            linarith [Real.pi_pos]
          linarith
        have h2 : (2 * (n : ℝ) - 1) * Real.pi / (n : ℝ) + 3 * Real.pi / (4 * (n : ℝ)) =
            2 * Real.pi - Real.pi / (4 * (n : ℝ)) := by
          field_simp [ne_of_gt hn_pos]; ring
        linarith
      exact lt_of_le_of_lt hmem.2 h2
  have hzOf_inj : Function.Injective zOf := by
    intro k₁ k₂ hEq
    by_contra hne
    wlog hlt : k₁.1 < k₂.1 generalizing k₁ k₂
    · exact this hEq.symm (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (fun h => hne (Fin.ext h.symm)))
    have hle1 : zOf k₁ ≤ arcR k₁ := (hzOf_spec k₁).1.1.2
    have hge2 : arcL k₂ ≤ zOf k₂ := (hzOf_spec k₂).1.1.1
    have hgap : arcR k₁ < arcL k₂ := by
      dsimp only [arcR, arcL, δ]
      have hk : (k₁.1 : ℝ) + 1 ≤ (k₂.1 : ℝ) := by exact_mod_cast hlt
      have h1 : ((k₁.1 : ℝ) + 1) * Real.pi / (n : ℝ) ≤ (k₂.1 : ℝ) * Real.pi / (n : ℝ) :=
        div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) (le_of_lt hn_pos)
      have h2 : (k₁.1 : ℝ) * Real.pi / (n : ℝ) + Real.pi / (4 * (n : ℝ)) <
          ((k₁.1 : ℝ) + 1) * Real.pi / (n : ℝ) - Real.pi / (4 * (n : ℝ)) := by
        rw [add_mul, one_mul, add_div]
        have : Real.pi / (4 * (n : ℝ)) + Real.pi / (4 * (n : ℝ)) = Real.pi / (2 * (n : ℝ)) := by ring
        have : Real.pi / (2 * (n : ℝ)) < Real.pi / (n : ℝ) := by
          rw [div_lt_div_iff₀ (by positivity) hn_pos]; nlinarith [Real.pi_pos]
        linarith
      linarith
    linarith
  have hrange_eq : Set.range zOf = {z ∈ Ico (-δ) (2 * Real.pi - δ) | g z = 0} := by
    ext z; constructor
    · rintro ⟨k, rfl⟩; exact hzOf_mem k
    · intro ⟨hz_Ico, hgz⟩
      obtain ⟨k, hk⟩ := hall_in_arcs z hz_Ico hgz
      exact ⟨k, ((hzOf_spec k).2 z ⟨hk, hgz⟩).symm⟩
  rw [← hrange_eq, ← Set.image_univ, hzOf_inj.encard_image, Set.encard_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  push_cast; rfl

end SurfaceCycles
