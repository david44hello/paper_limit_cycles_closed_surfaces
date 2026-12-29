-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
public import Periodic.Flow
public import Periodic.Profile
@[expose] public section
noncomputable section
open Real Set
namespace Periodic.Transport

/-- The scaled equation before changing the state variable. -/
def field (K : Kernel) (g H : ℝ → ℝ) (N : ℝ) : Scalar :=
  fun t v => -N * g t * K.eval v (H t)

/-- The state coordinate at a fixed value of the profile. -/
def coordinate (K : Kernel) (N h v : ℝ) : ℝ :=
  match K with
  | .reciprocal => √N / (v + h)
  | .radical => N / (2 * √(v + h^2))

def x (K : Kernel) (H : ℝ → ℝ) (N : ℝ) (z : ℝ → ℝ) (t : ℝ) : ℝ :=
  coordinate K N (H t) (z t)

def cubic (K : Kernel) (g H : ℝ → ℝ) (N : ℝ) : ℝ → ℝ :=
  match K with
  | .reciprocal => g
  | .radical => Profile.A (Profile.P H N) g

def quadratic (K : Kernel) (g H : ℝ → ℝ) (N : ℝ) : ℝ → ℝ :=
  match K with
  | .reciprocal => Profile.B H N
  | .radical => g

/-- The logarithm of the absolute state derivative, up to a constant in time. -/
def c (K : Kernel) (H z : ℝ → ℝ) (t : ℝ) : ℝ :=
  match K with
  | .reciprocal => -2 * log (z t + H t)
  | .radical => -3 / 2 * log (z t + H t ^ 2)

theorem hasDerivAt_abel (A B : ℝ → ℝ) (t u : ℝ) :
    HasDerivAt (abel A B t) (3 * A t * u^2 + 2 * B t * u) u := by
  have hu := hasDerivAt_id' u
  convert! ((hu.pow 3).const_mul (A t)).add ((hu.pow 2).const_mul (B t)) using 1
  norm_num
  ring

theorem hasDerivAt_field_reciprocal (g H : ℝ → ℝ) (N t v : ℝ) (hd : 0 < v + H t) :
    HasDerivAt (field .reciprocal g H N t) (N * g t / (v + H t)^2) v := by
  have hi := (hasDerivAt_const v (1 : ℝ)).fun_div
    ((hasDerivAt_id' v).add_const (H t)) hd.ne'
  convert! hi.const_mul (-N * g t) using 1
  ring

theorem hasDerivAt_field_radical (g H : ℝ → ℝ) (N t v : ℝ) (hd : 0 < v + H t ^ 2) :
    HasDerivAt (field .radical g H N t) (-N * g t / (2 * √(v + H t ^ 2))) v := by
  have hs := ((hasDerivAt_id' v).add_const (H t ^ 2)).sqrt hd.ne'
  convert! (hs.sub_const (H t)).const_mul (-N * g t) using 1
  ring

/-- The coordinate derivatives here are with respect to the original state. -/
theorem hasDerivAt_coordinate_reciprocal (N h v : ℝ) (hd : 0 < v + h) :
    HasDerivAt (coordinate .reciprocal N h) (-(√N / (v + h)^2)) v := by
  convert! (hasDerivAt_const v (√N)).fun_div ((hasDerivAt_id' v).add_const h) hd.ne' using 1
  ring

theorem hasDerivAt_coordinate_radical (N h v : ℝ) (hd : 0 < v + h^2) :
    HasDerivAt (coordinate .radical N h) (-(N / 4 / (√(v + h^2))^3)) v := by
  have hs := Real.sqrt_pos.2 hd
  have hd' := (((hasDerivAt_id' v).add_const (h^2)).sqrt hd.ne').const_mul 2
  convert! (hasDerivAt_const v N).fun_div hd' (mul_pos two_pos hs).ne' using 1
  field_simp
  ring

/-- The time-independent term in the logarithm of the absolute state derivative. -/
def logScale (K : Kernel) (N : ℝ) : ℝ :=
  match K with
  | .reciprocal => log (√N)
  | .radical => log (N / 4)

variable {d e : ℕ} {g H z : ℝ → ℝ} {N t : ℝ} {K : Kernel}

theorem log_abs_deriv_coordinate (K : Kernel) (hN : 0 < N) (hHt : 0 < H t)
    (hzt : 0 < z t) :
    log |deriv (coordinate K N (H t)) (z t)| = logScale K N + c K H z t := by
  cases K with
  | reciprocal =>
    have hd := add_pos hzt hHt
    rw [(hasDerivAt_coordinate_reciprocal N (H t) (z t) hd).deriv, abs_neg, Real.log_abs,
      Real.log_div (Real.sqrt_pos.2 hN).ne' (pow_ne_zero 2 hd.ne'), Real.log_pow]
    simp only [logScale, c, Nat.cast_ofNat]
    ring
  | radical =>
    have hd := add_pos_of_pos_of_nonneg hzt (sq_nonneg (H t))
    rw [(hasDerivAt_coordinate_radical N (H t) (z t) hd).deriv, abs_neg, Real.log_abs,
      Real.log_div (by positivity) (pow_ne_zero 3 (Real.sqrt_pos.2 hd).ne'),
      Real.log_pow, Real.log_sqrt hd.le]
    simp only [logScale, c, Nat.cast_ofNat]
    ring

/-- The logarithmic correction to the variational equation is an exact derivative. -/
theorem hasDerivAt_c (hH : Trig e H) (hN : 0 < N) (hHt : 0 < H t) (hzt : 0 < z t)
    (hz : HasDerivAt z (field K g H N t (z t)) t) :
    HasDerivAt (c K H z)
      (deriv (abel (cubic K g H N) (quadratic K g H N) t) (x K H N z t) -
        deriv (field K g H N t) (z t)) t := by
  have hH' := (Profile.trig_differentiable hH t).hasDerivAt
  rw [(hasDerivAt_abel ..).deriv]
  cases K with
  | reciprocal =>
    have hd := add_pos hzt hHt
    rw [(hasDerivAt_field_reciprocal g H N t (z t) hd).deriv]
    convert! ((hz.add hH').log hd.ne').const_mul (-2) using 1
    simp only [cubic, quadratic, x, coordinate, field, Kernel.eval, Profile.B, Pi.add_apply]
    have hs := Real.sqrt_pos.2 hN
    field_simp
    rw [Real.sq_sqrt hN.le]
    ring
  | radical =>
    have hd := add_pos_of_pos_of_nonneg hzt (sq_nonneg (H t))
    rw [(hasDerivAt_field_radical g H N t (z t) hd).deriv]
    convert! ((hz.add (hH'.pow 2)).log hd.ne').const_mul (-3 / 2) using 1
    simp only [cubic, quadratic, x, coordinate, field, Kernel.eval, Profile.A,
      Profile.deriv_P hH, Profile.P, Nat.cast_ofNat, Nat.reduceSub, pow_one,
      Pi.add_apply, Pi.pow_apply]
    have hs := Real.sqrt_pos.2 hd
    field_simp
    rw [Real.sq_sqrt hd.le]
    ring

/-- Along the scaled solution, differentiating the log of the absolute state
derivative gives the difference between the two variational integrands. -/
theorem hasDerivAt_log_abs_deriv_coordinate (hH : Trig e H) (hN : 0 < N)
    (hHt : 0 < H t) (hzt : 0 < z t) (hz : HasDerivAt z (field K g H N t (z t)) t) :
    HasDerivAt (fun s => log |deriv (coordinate K N (H s)) (z s)|)
      (deriv (abel (cubic K g H N) (quadratic K g H N) t) (x K H N z t) -
        deriv (field K g H N t) (z t)) t := by
  refine ((hasDerivAt_c hH hN hHt hzt hz).const_add (logScale K N)).congr_of_eventuallyEq ?_
  filter_upwards [((Profile.trig_differentiable hH t).continuousAt.eventually (lt_mem_nhds hHt)),
    hz.continuousAt.eventually (lt_mem_nhds hzt)] with s hs hzs
  exact log_abs_deriv_coordinate K hN hs hzs

/-- Continuity of the state derivative is only needed along the positive graph. -/
theorem continuousOn_deriv_field (K : Kernel) (N : ℝ) {s : Set ℝ}
    (hg : Continuous g) (hH : Continuous H) (hz : ContinuousOn z s)
    (hpos : ∀ t ∈ s, 0 < H t) (hzpos : ∀ t ∈ s, 0 < z t) :
    ContinuousOn (fun t => deriv (field K g H N t) (z t)) s := by
  cases K with
  | reciprocal =>
    have hd (t) (ht : t ∈ s) := add_pos (hzpos t ht) (hpos t ht)
    have hc : ContinuousOn (fun t => N * g t / (z t + H t)^2) s :=
      (continuousOn_const.mul hg.continuousOn).div ((hz.add hH.continuousOn).pow 2)
        (fun t ht => pow_ne_zero _ (hd t ht).ne')
    exact hc.congr fun t ht => (hasDerivAt_field_reciprocal g H N t (z t) (hd t ht)).deriv
  | radical =>
    have hd (t) (ht : t ∈ s) := add_pos_of_pos_of_nonneg (hzpos t ht) (sq_nonneg (H t))
    have hc : ContinuousOn (fun t => -N * g t / (2 * √(z t + H t^2))) s :=
      (continuousOn_const.mul hg.continuousOn).div
        (continuousOn_const.mul (hz.add (hH.continuousOn.pow 2)).sqrt)
        (fun t ht => (mul_pos two_pos (Real.sqrt_pos.2 (hd t ht))).ne')
    exact hc.congr fun t ht => (hasDerivAt_field_radical g H N t (z t) (hd t ht)).deriv

theorem continuousOn_x (K : Kernel) (N : ℝ) {s : Set ℝ} (hH : Continuous H)
    (hz : ContinuousOn z s) (hpos : ∀ t ∈ s, 0 < H t) (hzpos : ∀ t ∈ s, 0 < z t) :
    ContinuousOn (x K H N z) s := by
  cases K with
  | reciprocal =>
    exact continuousOn_const.div (hz.add hH.continuousOn)
      (fun t ht => (add_pos (hzpos t ht) (hpos t ht)).ne')
  | radical =>
    exact continuousOn_const.div (continuousOn_const.mul (hz.add (hH.continuousOn.pow 2)).sqrt)
      (fun t ht => (mul_pos two_pos (Real.sqrt_pos.2
        (add_pos_of_pos_of_nonneg (hzpos t ht) (sq_nonneg (H t))))).ne')

theorem continuousOn_deriv_abel (K : Kernel) (N : ℝ) {s : Set ℝ} (hg : Trig d g)
    (hH : Trig e H) (hx : ContinuousOn (x K H N z) s) :
    ContinuousOn (fun t => deriv (abel (cubic K g H N) (quadratic K g H N) t)
      (x K H N z t)) s := by
  have hA : Continuous (cubic K g H N) := by
    cases K with
    | reciprocal => exact (Profile.trig_contDiff hg).continuous
    | radical => exact (Profile.trig_contDiff (Profile.trig_A (Profile.trig_P hH N) hg)).continuous
  have hB : Continuous (quadratic K g H N) := by
    cases K with
    | reciprocal => exact (Profile.trig_contDiff (Profile.trig_B hH N)).continuous
    | radical => exact (Profile.trig_contDiff hg).continuous
  simp_rw [(hasDerivAt_abel ..).deriv]
  exact ((continuousOn_const.mul hA.continuousOn).mul (hx.pow 2)).add
    ((continuousOn_const.mul hB.continuousOn).mul hx)

/-- Before imposing the closing condition, the exponents differ by the change
in the logarithmic correction between the two ends of the interval. -/
theorem exponent_sub_eq (hg : Trig d g) (hH : Trig e H) (hN : 0 < N)
    (hpos : ∀ t ∈ Icc 0 turn, 0 < H t) (hz : Solves (field K g H N) 0 turn z)
    (hzpos : ∀ t ∈ Icc 0 turn, 0 < z t) :
    exponent (abel (cubic K g H N) (quadratic K g H N)) turn (x K H N z) -
      exponent (field K g H N) turn z = c K H z turn - c K H z 0 := by
  have hzc : ContinuousOn z (Icc 0 turn) :=
    fun t ht => (hz t ht).continuousAt.continuousWithinAt
  have hHc := (Profile.trig_contDiff hH).continuous
  have hx := continuousOn_x K N hHc hzc hpos hzpos
  have ha := (continuousOn_deriv_abel K N hg hH hx).intervalIntegrable_of_Icc
    (μ := MeasureTheory.volume) turn_pos.le
  have hf := (continuousOn_deriv_field K N (Profile.trig_contDiff hg).continuous hHc
    hzc hpos hzpos).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) turn_pos.le
  unfold exponent
  rw [← intervalIntegral.integral_sub ha hf]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ (ha.sub hf)
  rw [uIcc_of_le turn_pos.le]
  exact fun t ht => hasDerivAt_c hH hN (hpos t ht) (hzpos t ht) (hz t ht)

/-- A periodic profile and a closed trajectory give the same variational
exponent in the two state coordinates. -/
theorem exponent_eq (hg : Trig d g) (hH : Trig e H) (hpos : ∀ t, 0 < H t)
    (hN : 0 < N) (hz : Solves (field K g H N) 0 turn z) (hclose : z turn = z 0)
    (hzpos : ∀ t ∈ Icc 0 turn, 0 < z t) :
    exponent (abel (cubic K g H N) (quadratic K g H N)) turn (x K H N z) =
      exponent (field K g H N) turn z := by
  have hperiod : H turn = H 0 := by
    simpa only [turn, zero_add] using Profile.trig_periodic hH 0
  apply sub_eq_zero.mp
  rw [exponent_sub_eq hg hH hN (fun t _ => hpos t) hz hzpos]
  simp only [c, hperiod, hclose, sub_self]

theorem multiplier_eq (hg : Trig d g) (hH : Trig e H) (hpos : ∀ t, 0 < H t)
    (hN : 0 < N) (hz : Solves (field K g H N) 0 turn z) (hclose : z turn = z 0)
    (hzpos : ∀ t ∈ Icc 0 turn, 0 < z t) :
    exp (exponent (abel (cubic K g H N) (quadratic K g H N)) turn (x K H N z)) =
      exp (exponent (field K g H N) turn z) :=
  congrArg Real.exp (exponent_eq hg hH hpos hN hz hclose hzpos)

theorem exponent_reciprocal (hg : Trig d g) (hH : Trig e H) (hpos : ∀ t, 0 < H t)
    (hN : 0 < N) (hz : Solves (fun t v => -N * g t * Kernel.reciprocal.eval v (H t)) 0 turn z)
    (hclose : z turn = z 0) (hzpos : ∀ t ∈ Icc 0 turn, 0 < z t) :
    exponent (abel g (Profile.B H N)) turn (fun t => √N / (z t + H t)) =
      exponent (fun t v => -N * g t * Kernel.reciprocal.eval v (H t)) turn z :=
  exponent_eq (K := .reciprocal) hg hH hpos hN hz hclose hzpos

theorem exponent_radical (hg : Trig d g) (hH : Trig e H) (hpos : ∀ t, 0 < H t)
    (hN : 0 < N) (hz : Solves (fun t v => -N * g t * Kernel.radical.eval v (H t)) 0 turn z)
    (hclose : z turn = z 0) (hzpos : ∀ t ∈ Icc 0 turn, 0 < z t) :
    exponent (abel (Profile.A (Profile.P H N) g) g) turn
      (fun t => N / (2 * √(z t + H t^2))) =
      exponent (fun t v => -N * g t * Kernel.radical.eval v (H t)) turn z :=
  exponent_eq (K := .radical) hg hH hpos hN hz hclose hzpos

end Periodic.Transport
