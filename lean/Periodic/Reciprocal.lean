-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.MeasurableSpace.Defs
@[expose] public section
noncomputable section
open Real Filter Set Topology MeasureTheory
namespace Periodic

private theorem reciprocalChange_algebra (g N h r d : ℝ)
    (_hr : 0 < r) (hd : 0 < d) (hs : r ^ 2 = N) :
    g * (r / d) ^ 3 + (-h / r) * (r / d) ^ 2 =
      (0 * d - r * (-N * g / d + h)) / d ^ 2 := by
  subst N
  field_simp
  ring

theorem reciprocalChange (g N : ℝ) (Z H : ℝ → ℝ) (t h : ℝ)
    (hn : 0 < N) (hz : 0 < Z t) (hh : 0 ≤ H t)
    (hd : HasDerivAt H h t)
    (he : HasDerivAt Z (-N * g / (Z t + H t)) t) :
    let x := fun s => Real.sqrt N / (Z s + H s)
    HasDerivAt x (g * (x t)^3 + (-h / Real.sqrt N) * (x t)^2) t := by
  have hr : 0 < Real.sqrt N := Real.sqrt_pos.2 hn
  have hden : 0 < Z t + H t := add_pos_of_pos_of_nonneg hz hh
  have hs : (Real.sqrt N) ^ 2 = N := Real.sq_sqrt hn.le
  dsimp only
  rw [reciprocalChange_algebra g N h (Real.sqrt N) (Z t + H t) hr hden hs]
  exact (hasDerivAt_const t (Real.sqrt N)).div (he.add hd) hden.ne'

private theorem radicalChange_algebra (g N h u r : ℝ)
    (hn : 0 < N) (hr : 0 < r) :
    (-(2 * u / N) * (2 * h / N + g)) * (N / (2 * r)) ^ 3 +
        g * (N / (2 * r)) ^ 2 =
      (0 * (2 * r) -
        N * (2 * ((-N * g * (r - u) + (h * u + u * h)) / (2 * r)))) /
        (2 * r) ^ 2 := by
  field_simp
  ring

theorem radicalChange (g N : ℝ) (Z H : ℝ → ℝ) (t h : ℝ)
    (hn : 0 < N) (hz : 0 < Z t) (hh : 0 < H t)
    (hd : HasDerivAt H h t)
    (he : HasDerivAt Z (-N * g * (Real.sqrt (Z t + H t ^ 2) - H t)) t) :
    let x := fun s => N / (2 * Real.sqrt (Z s + H s ^ 2))
    let p := 2 * H t / N
    HasDerivAt x ((-p * (2*h/N+g)) * (x t)^3 + g * (x t)^2) t ∧ x t < 1 / p := by
  have hrad : 0 < Z t + H t ^ 2 := by positivity
  have hr : 0 < Real.sqrt (Z t + H t ^ 2) := Real.sqrt_pos.2 hrad
  have hden : 0 < 2 * Real.sqrt (Z t + H t ^ 2) := by positivity
  have hHsq : HasDerivAt (fun s => H s ^ 2) (h * H t + H t * h) t := by
    simp only [pow_two]
    exact hd.mul hd
  have hsqrt := (he.add hHsq).sqrt hrad.ne'
  have hlt : H t < Real.sqrt (Z t + H t ^ 2) := by
    by_contra! hle
    have hsq := pow_le_pow_left₀ hr.le hle 2
    rw [Real.sq_sqrt hrad.le] at hsq
    linarith
  dsimp only
  constructor
  · rw [radicalChange_algebra g N h (H t) (Real.sqrt (Z t + H t ^ 2)) hn hr]
    exact (hasDerivAt_const t N).div (hsqrt.const_mul (2 : ℝ)) hden.ne'
  · rw [one_div, inv_div]
    exact div_lt_div_of_pos_left hn (by positivity) (by linarith)

end Periodic
