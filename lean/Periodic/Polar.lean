-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
public import Periodic.Center
@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Periodic.Polar
open Periodic.Center

/-! The angle increases clockwise from the negative horizontal axis. The
scaled radial coordinate remains an independent variable even at ε = 0. -/

def X (ε θ u : ℝ) := -√(1 + ε * u) * cos θ

def Y (ε θ u : ℝ) := √(1 + ε * u) * sin θ

def Z (ε θ u : ℝ) : Plane := (X ε θ u, Y ε θ u)

/-- Angular speed before the positive change of time. -/
def W (d : ℕ) (A B : ℝ → ℝ) (δ ε θ u : ℝ) :=
  P d δ (X ε θ u) u - ε * X ε θ u * f A B (X ε θ u) u / (2 * (1 + ε * u))

/-- The scaled radial equation with the angle as independent variable. -/
def G (d : ℕ) (A B : ℝ → ℝ) (δ ε θ u : ℝ) :=
  Y ε θ u * f A B (X ε θ u) u / W d A B δ ε θ u

/-- Angular speed in the original time variable. -/
def rate (d : ℕ) (A B : ℝ → ℝ) (κ δ ε ρ τ θ u : ℝ) :=
  (ρ ^ 2 + (Y ε θ u) ^ 2) * S (κ * (X ε θ u + τ) * u) * W d A B δ ε θ u

variable {d : ℕ} {A B : ℝ → ℝ} {κ δ ε ρ τ θ u : ℝ}

theorem rate_pos (κ τ : ℝ) (hρ : 0 < ρ) (hW : 0 < W d A B δ ε θ u) :
    0 < rate d A B κ δ ε ρ τ θ u :=
  mul_pos (mul_pos (add_pos_of_pos_of_nonneg (sq_pos_of_pos hρ) (sq_nonneg _)) (S_pos _)) hW

section Velocity

theorem radius_sq (θ : ℝ) (hr : 0 ≤ 1 + ε * u) :
    X ε θ u ^ 2 + Y ε θ u ^ 2 = 1 + ε * u := by
  unfold X Y
  rw [mul_pow, neg_sq, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one, sq_sqrt hr]

theorem scale_X_Y (θ : ℝ) (hε : ε ≠ 0) (hr : 0 ≤ 1 + ε * u) :
    scale ε (X ε θ u) (Y ε θ u) = u := by
  rw [scale, radius_sq θ hr, add_sub_cancel_left, mul_div_cancel_left₀ _ hε]

/-- The angular derivative is a clockwise rotation through a right angle
plus the radial displacement given by the logarithmic derivative of the radius. -/
theorem hasDerivAt_Z {U : ℝ → ℝ} {v : ℝ} (hU : HasDerivAt U v θ)
    (hr : 0 < 1 + ε * U θ) :
    HasDerivAt (fun s => Z ε s (U s))
      (Y ε θ (U θ) + ε * v / (2 * (1 + ε * U θ)) * X ε θ (U θ),
       -X ε θ (U θ) + ε * v / (2 * (1 + ε * U θ)) * Y ε θ (U θ)) θ := by
  have hR : HasDerivAt (fun s => √(1 + ε * U s))
      (ε * v / (2 * (1 + ε * U θ)) * √(1 + ε * U θ)) θ := by
    refine (((hU.const_mul ε).const_add 1).sqrt hr.ne').congr_deriv ?_
    have hs := Real.sqrt_pos.mpr hr
    field_simp
    rw [sq_sqrt hr.le]
  refine ((hR.neg.mul (hasDerivAt_cos θ)).prodMk
    (hR.mul (hasDerivAt_sin θ))).congr_deriv ?_
  simp only [X, Y, Pi.neg_apply]
  apply Prod.ext <;> dsimp <;> ring

/-- Multiplication by the angular speed recovers the two polynomial
components. No division by either Cartesian coordinate is needed. -/
private theorem velocity_identity {x y r p b w g ε : ℝ}
    (hr : 0 < r) (hxy : x ^ 2 + y ^ 2 = r)
    (hw : w = p - ε * x * b / (2 * r)) (hg : g * w = y * b) :
    w • (y + ε * g / (2 * r) * x, -x + ε * g / (2 * r) * y) =
      (y * p, -x * p + ε / 2 * b) := by
  have hw' : 2 * r * (w - p) = -(ε * x * b) := by
    rw [hw, sub_right_comm, sub_self, zero_sub, mul_neg, mul_div_cancel₀ _ (by positivity)]
  apply Prod.ext
  · change w * (y + ε * g / (2 * r) * x) = y * p
    field_simp
    linear_combination y * hw' + ε * x * hg
  · change w * (-x + ε * g / (2 * r) * y) = -x * p + ε / 2 * b
    field_simp
    linear_combination -x * hw' + ε * y * hg + ε * b * hxy

/-- A solution of the radial equation parametrizes the polynomial field
by angle, including at the two horizontal axis crossings. -/
theorem hasDerivAt_Z_field (κ τ : ℝ) {U : ℝ → ℝ}
    (hU : HasDerivAt U (G d A B δ ε θ (U θ)) θ)
    (hr : 0 < 1 + ε * U θ) (hW : 0 < W d A B δ ε θ (U θ))
    (hε : 0 < ε) (hρ : 0 < ρ) :
    HasDerivAt (fun s => Z ε s (U s))
      ((rate d A B κ δ ε ρ τ θ (U θ))⁻¹ •
        field d A B κ δ ε ρ τ (Z ε θ (U θ))) θ := by
  have hv := velocity_identity (p := P d δ (X ε θ (U θ)) (U θ))
    (b := f A B (X ε θ (U θ)) (U θ)) (w := W d A B δ ε θ (U θ))
    (g := G d A B δ ε θ (U θ)) (ε := ε) hr (radius_sq θ hr.le)
    rfl (div_mul_cancel₀ _ hW.ne')
  refine (hasDerivAt_Z hU hr).congr_deriv ((eq_inv_smul_iff₀ (rate_pos κ τ hρ hW).ne').mpr ?_)
  rw [rate, mul_smul, hv]
  simp only [field, Z, factor, scale_X_Y θ hε.ne' hr.le]
  rfl

theorem hasDerivAt_Z_of_solves (κ τ : ℝ) {U : ℝ → ℝ} {a b : ℝ}
    (hU : Solves (G d A B δ ε) a b U) (hε : 0 < ε) (hρ : 0 < ρ)
    (hr : ∀ θ ∈ Icc a b, 0 < 1 + ε * U θ)
    (hW : ∀ θ ∈ Icc a b, 0 < W d A B δ ε θ (U θ)) :
    ∀ θ ∈ Icc a b, HasDerivAt (fun s => Z ε s (U s))
      ((rate d A B κ δ ε ρ τ θ (U θ))⁻¹ •
        field d A B κ δ ε ρ τ (Z ε θ (U θ))) θ :=
  fun θ hθ => hasDerivAt_Z_field κ τ (hU θ hθ) (hr θ hθ) (hW θ hθ) hε hρ

end Velocity

/-! Reflection across the horizontal axis reverses the radial equation. -/

theorem X_turn_sub (ε θ u : ℝ) : X ε (turn - θ) u = X ε θ u := by
  simp only [X, turn, cos_two_pi_sub]

theorem Y_turn_sub (ε θ u : ℝ) : Y ε (turn - θ) u = -Y ε θ u := by
  simp only [Y, turn, sin_two_pi_sub, mul_neg]

theorem W_turn_sub (d : ℕ) (A B : ℝ → ℝ) (δ ε θ u : ℝ) :
    W d A B δ ε (turn - θ) u = W d A B δ ε θ u := by
  simp only [W, X_turn_sub]

theorem G_turn_sub (d : ℕ) (A B : ℝ → ℝ) (δ ε θ u : ℝ) :
    G d A B δ ε (turn - θ) u = -G d A B δ ε θ u := by
  simp only [G, Y_turn_sub, X_turn_sub, W_turn_sub, neg_mul, neg_div]

theorem rate_turn_sub (d : ℕ) (A B : ℝ → ℝ) (κ δ ε ρ τ θ u : ℝ) :
    rate d A B κ δ ε ρ τ (turn - θ) u = rate d A B κ δ ε ρ τ θ u := by
  simp only [rate, Y_turn_sub, X_turn_sub, W_turn_sub, neg_sq]

section Abel

@[simp] theorem W_zero_zero (d : ℕ) (A B : ℝ → ℝ) (θ u : ℝ) :
    W d A B 0 0 θ u = 1 := by
  simp [W, P]

theorem G_zero_zero (d : ℕ) (A B : ℝ → ℝ) (θ u : ℝ) :
    G d A B 0 0 θ u = sin θ * f A B (-cos θ) u := by
  simp [G, X, Y]

/-- The Abel solution traversed forward on the upper semicircle and
backward on the lower semicircle. -/
def U0 (v : ℝ → ℝ) (θ : ℝ) := v (Center.t (-cos θ))

@[simp] theorem U0_zero (v : ℝ → ℝ) : U0 v 0 = v 0 := by
  norm_num [U0, Center.t]

@[simp] theorem U0_pi (v : ℝ → ℝ) : U0 v π = v 1 := by
  norm_num [U0, Center.t]

@[simp] theorem U0_turn (v : ℝ → ℝ) : U0 v turn = v 0 := by
  norm_num [U0, turn, Center.t]

theorem t_neg_cos_mem (θ : ℝ) : Center.t (-cos θ) ∈ Icc (0 : ℝ) 1 := by
  have h : |(-cos θ) ^ 3| ≤ 1 := by
    rw [abs_pow, abs_neg]
    exact pow_le_one₀ (abs_nonneg _) (abs_cos_le_one θ)
  obtain ⟨hl, hr⟩ := abs_le.mp h
  unfold Center.t
  constructor <;> linarith

theorem hasDerivAt_U0 (d : ℕ) {v : ℝ → ℝ} (hv : Solves (abel A B) 0 1 v) (θ : ℝ) :
    HasDerivAt (U0 v) (G d A B 0 0 θ (U0 v θ)) θ := by
  have ht := (((hasDerivAt_cos θ).neg.fun_pow 3).const_add 1).div_const 2
  refine ((hv _ (t_neg_cos_mem θ)).comp θ ht).congr_deriv ?_
  rw [G_zero_zero]
  simp only [U0, f, Center.t, Pi.neg_apply, Nat.cast_ofNat]
  ring

theorem solves_U0 (d : ℕ) {v : ℝ → ℝ} (hv : Solves (abel A B) 0 1 v) :
    Solves (G d A B 0 0) 0 turn (U0 v) :=
  fun θ _ => hasDerivAt_U0 d hv θ

end Abel

section Regularity
open scoped ContDiff

private theorem poly_contDiff (hA : Poly d A) (n : WithTop ℕ∞) : ContDiff ℝ n A := by
  obtain ⟨p, _, hp⟩ := hA
  rw [funext hp]
  exact p.contDiff_aeval n

/-! The composition rules allow the angle, the radial coordinate and the
parameters to depend on a common variable. -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : E}
  {n : WithTop ℕ∞} {D e a v : E → ℝ}

theorem X_comp_contDiffAt (he : ContDiffAt ℝ n e z) (ha : ContDiffAt ℝ n a z)
    (hv : ContDiffAt ℝ n v z) (hr : 0 < 1 + e z * v z) :
    ContDiffAt ℝ n (fun p => X (e p) (a p) (v p)) z :=
  ((contDiffAt_const.add (he.mul hv)).sqrt hr.ne').neg.mul ha.cos

theorem Y_comp_contDiffAt (he : ContDiffAt ℝ n e z) (ha : ContDiffAt ℝ n a z)
    (hv : ContDiffAt ℝ n v z) (hr : 0 < 1 + e z * v z) :
    ContDiffAt ℝ n (fun p => Y (e p) (a p) (v p)) z :=
  ((contDiffAt_const.add (he.mul hv)).sqrt hr.ne').mul ha.sin

private theorem f_comp_contDiffAt {x : E → ℝ} (hA : Poly d A) (hB : Poly d B)
    (hx : ContDiffAt ℝ n x z) (hv : ContDiffAt ℝ n v z) :
    ContDiffAt ℝ n (fun p => f A B (x p) (v p)) z := by
  have ht : ContDiffAt ℝ n (fun p => Center.t (x p)) z := by
    unfold Center.t
    fun_prop
  have hAt := (poly_contDiff hA n).contDiffAt.fun_comp z ht
  have hBt := (poly_contDiff hB n).contDiffAt.fun_comp z ht
  exact (contDiffAt_const.mul (hx.pow 2)).mul
    ((hAt.mul (hv.pow 3)).add (hBt.mul (hv.pow 2)))

theorem W_comp_contDiffAt (hA : Poly d A) (hB : Poly d B)
    (hD : ContDiffAt ℝ n D z) (he : ContDiffAt ℝ n e z) (ha : ContDiffAt ℝ n a z)
    (hv : ContDiffAt ℝ n v z) (hr : 0 < 1 + e z * v z) :
    ContDiffAt ℝ n (fun p => W d A B (D p) (e p) (a p) (v p)) z := by
  have hx := X_comp_contDiffAt he ha hv hr
  have hf := f_comp_contDiffAt hA hB hx hv
  have hp : ContDiffAt ℝ n (fun p => P d (D p) (X (e p) (a p) (v p)) (v p)) z := by
    unfold P
    fun_prop
  exact hp.sub (((he.mul hx).mul hf).div
    (contDiffAt_const.mul (contDiffAt_const.add (he.mul hv))) (mul_pos two_pos hr).ne')

theorem G_comp_contDiffAt (hA : Poly d A) (hB : Poly d B)
    (hD : ContDiffAt ℝ n D z) (he : ContDiffAt ℝ n e z) (ha : ContDiffAt ℝ n a z)
    (hv : ContDiffAt ℝ n v z) (hr : 0 < 1 + e z * v z)
    (hW : 0 < W d A B (D z) (e z) (a z) (v z)) :
    ContDiffAt ℝ n (fun p => G d A B (D p) (e p) (a p) (v p)) z := by
  have hx := X_comp_contDiffAt he ha hv hr
  have hy := Y_comp_contDiffAt he ha hv hr
  exact (hy.mul (f_comp_contDiffAt hA hB hx hv)).div
    (W_comp_contDiffAt hA hB hD he ha hv hr) hW.ne'

theorem rate_comp_contDiffAt {k r t : E → ℝ} (hA : Poly d A) (hB : Poly d B)
    (hk : ContDiffAt ℝ n k z) (hD : ContDiffAt ℝ n D z) (he : ContDiffAt ℝ n e z)
    (hr : ContDiffAt ℝ n r z) (ht : ContDiffAt ℝ n t z) (ha : ContDiffAt ℝ n a z)
    (hv : ContDiffAt ℝ n v z) (hpos : 0 < 1 + e z * v z) :
    ContDiffAt ℝ n (fun p => rate d A B (k p) (D p) (e p) (r p) (t p) (a p) (v p)) z := by
  have hx := X_comp_contDiffAt he ha hv hpos
  have hy := Y_comp_contDiffAt he ha hv hpos
  have hw := W_comp_contDiffAt hA hB hD he ha hv hpos
  unfold rate S
  fun_prop

/-- Joint regularity in the two perturbation parameters, angle and scaled radius. -/
theorem G_contDiffAt (hA : Poly d A) (hB : Poly d B) (n : WithTop ℕ∞)
    (hr : 0 < 1 + ε * u) (hW : 0 < W d A B δ ε θ u) :
    ContDiffAt ℝ n (fun p : ℝ × ℝ × ℝ × ℝ => G d A B p.1 p.2.1 p.2.2.1 p.2.2.2)
      (δ, ε, θ, u) := by
  apply G_comp_contDiffAt hA hB <;> first | assumption | fun_prop

/-- The rate is smooth across zeros of the angular factor as well. -/
theorem rate_contDiffAt (hA : Poly d A) (hB : Poly d B) (κ ρ τ : ℝ) (n : WithTop ℕ∞)
    (δ θ : ℝ) (hr : 0 < 1 + ε * u) :
    ContDiffAt ℝ n (fun p : ℝ × ℝ × ℝ × ℝ => rate d A B κ p.1 p.2.1 ρ τ p.2.2.1 p.2.2.2)
      (δ, ε, θ, u) := by
  apply rate_comp_contDiffAt hA hB <;> first | assumption | fun_prop

theorem G_analyticAt (hA : Poly d A) (hB : Poly d B)
    (hr : 0 < 1 + ε * u) (hW : 0 < W d A B δ ε θ u) :
    AnalyticAt ℝ (fun p : ℝ × ℝ × ℝ × ℝ => G d A B p.1 p.2.1 p.2.2.1 p.2.2.2)
      (δ, ε, θ, u) :=
  (G_contDiffAt hA hB ω hr hW).analyticAt

theorem rate_analyticAt (hA : Poly d A) (hB : Poly d B) (κ ρ τ δ θ : ℝ)
    (hr : 0 < 1 + ε * u) :
    AnalyticAt ℝ (fun p : ℝ × ℝ × ℝ × ℝ => rate d A B κ p.1 p.2.1 ρ τ p.2.2.1 p.2.2.2)
      (δ, ε, θ, u) :=
  (rate_contDiffAt hA hB κ ρ τ ω δ θ hr).analyticAt

end Regularity

end Periodic.Polar
