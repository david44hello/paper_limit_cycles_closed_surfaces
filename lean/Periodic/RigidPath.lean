-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
@[expose] public section
noncomputable section
open Real Set Filter Topology

namespace Periodic.RigidPath

/-- The equation in the rescaled squared radius, with the angle as time. -/
def F {n : ℕ} (A : Fin (n+1) → Scalar) (ε : ℝ) : Scalar := fun t s =>
  (1+ε*s) * ∑ j, A j (√(1+ε*s)*cos t) (√(1+ε*s)*sin t) * s^j.val

/-- The radial coefficient of the rigid field. -/
def R {n : ℕ} (A : Fin (n+1) → Scalar) (ε : ℝ) : Scalar := fun x y =>
  ε/2 * ∑ j, A j x y * (scale ε x y)^j.val

variable {n d : ℕ} {A : Fin (n+1) → Scalar} {ε : ℝ}

/-- On the unit circle the coefficients restrict to the original trigonometric data. -/
theorem F_zero (A : Fin (n+1) → Scalar) :
    F A 0 = scalarEq n (fun j t => A j (cos t) (sin t)) := by
  funext t s
  simp [F, scalarEq]

theorem F_zero_of_coefficients {a : Fin (n+1) → ℝ → ℝ}
    (ha : ∀ j t, a j t = A j (cos t) (sin t)) : F A 0 = scalarEq n a := by
  rw [F_zero, show a = (fun j t => A j (cos t) (sin t)) from funext fun j => funext (ha j)]

private theorem deg_pow {f : Scalar} (hf : Deg 1 d f) (m : ℕ) :
    Deg 1 (d * m) (fun x y => f x y ^ m) := by
  induction m with
  | zero => simpa using (Deg.const (k := 1) 1)
  | succ m ih =>
    simp only [pow_succ, Nat.mul_succ]
    exact ih.mul hf

private theorem deg_sum {ι : Type*} (S : Finset ι) (f : ι → Scalar)
    (hf : ∀ i, Deg 1 d (f i)) : Deg 1 d (fun x y => ∑ i ∈ S, f i x y) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (Deg.const 0).mono (Nat.zero_le d)
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add ih

theorem deg_scale (ε : ℝ) : Deg 1 2 (scale ε) := by
  have h : Deg 1 2 (fun x y => x*x + y*y) :=
    (Deg.fst.mul Deg.fst).add (Deg.snd.mul Deg.snd)
  unfold scale
  simp only [pow_two, sub_eq_add_neg, div_eq_mul_inv]
  exact (h.add ((Deg.const (-1)).mono (by decide))).mul (Deg.const ε⁻¹)

/-- Each power of the rescaled squared radius costs two degrees. -/
theorem deg_R (hA : ∀ j, Deg 1 d (A j)) (ε : ℝ) : Deg 1 (d+2*n) (R A ε) := by
  have h : ∀ j : Fin (n+1), Deg 1 (d+2*n)
      (fun x y => A j x y * (scale ε x y)^j.val) := by
    intro j
    exact ((hA j).mul (deg_pow (deg_scale ε) j.val)).mono (by omega)
  unfold R
  simpa only [Nat.zero_add] using (Deg.const (ε/2)).mul (deg_sum Finset.univ _ h)

/-- Multiplication by each coordinate raises the degree bound by one. -/
theorem fieldDeg_rigid {G : Scalar} (hG : Deg 1 d G) : FieldDeg (d+1) (rigid G) := by
  have hneg : Deg 1 1 (fun _ y => -y) := by
    simpa using (Deg.const (k := 1) (-1)).mul Deg.snd
  exact ⟨(hneg.mono (by omega)).add ((Deg.fst.mul hG).mono (by omega)),
    (Deg.fst.mono (by omega)).add ((Deg.snd.mul hG).mono (by omega))⟩

theorem fieldDeg (hA : ∀ j, Deg 1 d (A j)) (ε : ℝ) :
    FieldDeg (d+2*n+1) (rigid (R A ε)) :=
  fieldDeg_rigid (deg_R hA ε)

/-- Recover the scalar coordinate from its polar point. -/
theorem scale_polar {s : ℝ} (hε : 0 < ε) (hs : 0 ≤ 1+ε*s) (t : ℝ) :
    scale ε (√(1+ε*s)*cos t) (√(1+ε*s)*sin t) = s := by
  rw [scale, mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one, sq_sqrt hs]
  exact (div_eq_iff hε.ne').2 (by ring)

/-- The change of variables intertwines the scalar and radial equations. -/
theorem mul_F {s : ℝ} (A : Fin (n+1) → Scalar) (hε : 0 < ε) (hs : 0 ≤ 1+ε*s)
    (t : ℝ) :
    ε * F A ε t s =
      2 * (1+ε*s) * R A ε (√(1+ε*s)*cos t) (√(1+ε*s)*sin t) := by
  simp only [F, R, scale_polar hε hs]
  ring

/-- The radial speed and unit angular speed combine to give the rigid field. -/
theorem isPath_radial {G : Scalar} {r : ℝ → ℝ}
    (hr : ∀ t, HasDerivAt r (r t * G (r t * cos t) (r t * sin t)) t) :
    IsPath (rigid G) (radial r) := by
  intro t
  convert! ((hr t).mul (hasDerivAt_cos t)).prodMk ((hr t).mul (hasDerivAt_sin t)) using 1
  apply Prod.ext <;> simp only [rigid, radial] <;> ring

variable {u : ℝ → ℝ}

/-- Differentiating the square root gives the radial component of the field. -/
theorem isPath (hε : 0 < ε) (hu : ∀ t, HasDerivAt u (F A ε t (u t)) t)
    (hpos : ∀ t, 0 < 1+ε*u t) :
    IsPath (rigid (R A ε)) (radial (fun t => √(1+ε*u t))) := by
  apply isPath_radial
  intro t
  have h := (((hu t).const_mul ε).const_add 1).sqrt (hpos t).ne'
  convert h using 1
  symm
  rw [div_eq_iff (mul_pos two_pos (sqrt_pos.2 (hpos t))).ne', mul_F A hε (hpos t).le t]
  linear_combination
    -2 * R A ε (√(1+ε*u t)*cos t) (√(1+ε*u t)*sin t) * sq_sqrt (hpos t).le

/-- A positive polar graph cannot return to its initial point before a full turn. -/
theorem leastPeriod_radial {r : ℝ → ℝ} (hper : Function.Periodic r turn)
    (hr : ∀ t, 0 < r t) : LeastPeriod (radial r) turn := by
  refine ⟨two_pi_pos, ?_, ?_⟩
  · intro t
    rw [radial, radial, hper t, turn, cos_add_two_pi, sin_add_two_pi]
  · intro s hs e
    have hrad (t : ℝ) : (radial r t).1 ^ 2 + (radial r t).2 ^ 2 = r t ^ 2 := by
      change (r t * cos t)^2 + (r t * sin t)^2 = _
      rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]
    have hsq : r s ^ 2 = r 0 ^ 2 := by rw [← hrad s, ← hrad 0, e]
    have heq := (sq_eq_sq₀ (hr s).le (hr 0).le).mp hsq
    have hcos : cos s = 1 := by
      apply mul_left_cancel₀ (hr s).ne'
      simpa only [radial, cos_zero, ← heq] using congrArg Prod.fst e
    exact hs.1.ne' ((cos_eq_one_iff_of_lt_of_lt
      ((neg_neg_of_pos two_pi_pos).trans hs.1) hs.2).mp hcos)

theorem leastPeriod (hper : Function.Periodic u turn) (hpos : ∀ t, 0 < 1+ε*u t) :
    LeastPeriod (radial (fun t => √(1+ε*u t))) turn := by
  apply leastPeriod_radial
  · intro t
    simp only [hper t]
  · exact fun t => sqrt_pos.2 (hpos t)

/-- A periodic scalar solution in the polar chart lifts to an orbit of least period one turn. -/
theorem isPath_leastPeriod (hper : Function.Periodic u turn)
    (hu : ∀ t, HasDerivAt u (F A ε t (u t)) t) (hε : 0 < ε) (hpos : ∀ t, 0 < 1+ε*u t) :
    IsPath (rigid (R A ε)) (radial (fun t => √(1+ε*u t))) ∧
      LeastPeriod (radial (fun t => √(1+ε*u t))) turn :=
  ⟨isPath hε hu hpos, leastPeriod hper hpos⟩

/-! ### Divergence and the scalar variational equation -/

/-- The rotation has zero divergence. The radial part contributes twice its
coefficient and the derivative of the coefficient in the radial direction. -/
theorem divergence_rigid {G : Scalar} {p : Plane} {D : Plane →L[ℝ] ℝ}
    (hG : HasFDerivAt (Function.uncurry G) D p) :
    divergence (rigid G) p = 2 * G p.1 p.2 + D p := by
  have hx : HasDerivAt (fun x => G x p.2) (D (1,0)) p.1 :=
    hG.comp_hasDerivAt_of_eq p.1
      ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)) rfl
  have hy : HasDerivAt (fun y => G p.1 y) (D (0,1)) p.2 :=
    hG.comp_hasDerivAt_of_eq p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)) rfl
  have hvx : HasDerivAt (fun x => (rigid G (x,p.2)).1)
      (1 * G p.1 p.2 + p.1 * D (1,0)) p.1 :=
    ((hasDerivAt_id' p.1).mul hx).const_add (-p.2)
  have hvy : HasDerivAt (fun y => (rigid G (p.1,y)).2)
      (1 * G p.1 p.2 + p.2 * D (0,1)) p.2 :=
    ((hasDerivAt_id' p.2).mul hy).const_add p.1
  have hD : D p = p.1 * D (1,0) + p.2 * D (0,1) := calc
    D p = D (p.1 • ((1,0) : Plane) + p.2 • ((0,1) : Plane)) := by
      congr 1
      ext <;> simp
    _ = _ := by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [divergence, hvx.deriv, hvy.deriv, hD]
  ring

private theorem differentiable_of_deg {G : Scalar} (hG : Deg 1 d G) :
    Differentiable ℝ (Function.uncurry G) := by
  induction hG with
  | const c => exact differentiable_const c
  | fst => exact differentiable_fst
  | snd => exact differentiable_snd
  | add _ _ hf hg => exact hf.add hg
  | mul _ _ hf hg => exact hf.mul hg
  | mono _ _ hf => exact hf

/-- At fixed angle, varying the scalar coordinate moves along a ray. -/
private theorem hasDerivAt_polar {s : ℝ} (hs : 0 < 1+ε*s) (t : ℝ) :
    HasDerivAt (fun w => (√(1+ε*w)*cos t, √(1+ε*w)*sin t) : ℝ → Plane)
      ((ε / (2 * (1+ε*s))) • (√(1+ε*s)*cos t, √(1+ε*s)*sin t)) s := by
  have ha : HasDerivAt (fun w => 1+ε*w) ε s := (hasDerivAt_const_mul ε).const_add 1
  have hr : HasDerivAt (fun w => √(1+ε*w)) (ε / (2 * (1+ε*s)) * √(1+ε*s)) s := by
    convert ha.sqrt hs.ne' using 1
    have hroot := sqrt_pos.2 hs
    field_simp
    rw [sq_sqrt hs.le]
  convert! (hr.mul_const (cos t)).prodMk (hr.mul_const (sin t)) using 1
  ext <;> simp [mul_assoc]

/-- The polar change of coordinates has constant area factor. Thus the coefficient
of the scalar variational equation is exactly the planar divergence. -/
theorem hasDerivAt_F (hA : ∀ j, Deg 1 d (A j)) (hε : 0 < ε) {s : ℝ}
    (hs : 0 < 1+ε*s) (t : ℝ) :
    HasDerivAt (F A ε t) (divergence (rigid (R A ε))
      (√(1+ε*s)*cos t, √(1+ε*s)*sin t)) s := by
  let p : ℝ → Plane := fun w => (√(1+ε*w)*cos t, √(1+ε*w)*sin t)
  let G := R A ε
  let D := fderiv ℝ (Function.uncurry G) (p s)
  have hG : HasFDerivAt (Function.uncurry G) D (p s) :=
    (differentiable_of_deg (deg_R hA ε) (p s)).hasFDerivAt
  have hcomp : HasDerivAt (fun w => G (p w).1 (p w).2)
      (ε / (2 * (1+ε*s)) * D (p s)) s := by
    rw [← smul_eq_mul, ← map_smul]
    exact hG.comp_hasDerivAt s (hasDerivAt_polar hs t)
  have ha : HasDerivAt (fun w => 1+ε*w) ε s := (hasDerivAt_const_mul ε).const_add 1
  have hd : HasDerivAt (fun w => 2 / ε * ((1+ε*w) * G (p w).1 (p w).2))
      (divergence (rigid G) (p s)) s := by
    rw [divergence_rigid hG]
    convert! (ha.mul hcomp).const_mul (2/ε) using 1
    field_simp
  apply hd.congr_of_eventuallyEq
  filter_upwards [ha.continuousAt.eventually (lt_mem_nhds hs)] with w hw
  apply mul_left_cancel₀ hε.ne'
  rw [mul_F A hε (le_of_lt hw) t]
  change 2 * (1+ε*w) * G (p w).1 (p w).2 = _
  field_simp

theorem divergence_radial (hA : ∀ j, Deg 1 d (A j)) (hε : 0 < ε)
    (hpos : ∀ t, 0 < 1+ε*u t) (t : ℝ) :
    divergence (rigid (R A ε)) (radial (fun w => √(1+ε*u w)) t) =
      deriv (F A ε t) (u t) :=
  (hasDerivAt_F hA hε (hpos t) t).deriv.symm

/-- The divergence integral over one turn equals the exponent in the scalar first variation. -/
theorem integral_divergence_radial (hA : ∀ j, Deg 1 d (A j)) (hε : 0 < ε)
    (hpos : ∀ t, 0 < 1+ε*u t) :
    (∫ t in (0:ℝ)..turn, divergence (rigid (R A ε)) (radial (fun w => √(1+ε*u w)) t)) =
      ∫ t in (0:ℝ)..turn, deriv (F A ε t) (u t) := by
  simp_rw [divergence_radial hA hε hpos]

end Periodic.RigidPath
