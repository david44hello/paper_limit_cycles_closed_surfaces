-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Periodic.Center

/-- Cubic change of time from the diameter to the unit interval. -/
def t (x : ℝ) : ℝ := (1 + x ^ 3) / 2

/-- The least natural exponent whose double is at least three times the degree plus one. -/
def m (d : ℕ) : ℕ := (3 * d + 2) / 2

def S (v : ℝ) : ℝ := 1 + v + v ^ 2

def f (A B : ℝ → ℝ) : Scalar :=
  fun x u => 3 / 2 * x ^ 2 * abel A B (t x) u

def P (d : ℕ) (δ : ℝ) : Scalar :=
  fun x u => 1 + δ * (1 + x ^ 2) ^ m d * (1 + u ^ 2) ^ 2

def Q (d : ℕ) (A B : ℝ → ℝ) (δ ε : ℝ) : Scalar :=
  fun x u => -x * P d δ x u + ε / 2 * f A B x u

/-- The two factors that change the traversal time. -/
def factor (κ ε ρ τ : ℝ) : Scalar :=
  fun x y => (ρ ^ 2 + y ^ 2) * S (κ * (x + τ) * scale ε x y)

/-- The polynomial vector field in the original coordinates. -/
def field (d : ℕ) (A B : ℝ → ℝ) (κ δ ε ρ τ : ℝ) : Field :=
  fun z =>
    let u := scale ε z.1 z.2
    let s := factor κ ε ρ τ z.1 z.2
    (s * (z.2 * P d δ z.1 u), s * Q d A B δ ε z.1 u)

/-- The equation for the scaled radius as a function of abscissa. -/
def slope (d : ℕ) (A B : ℝ → ℝ) (δ : ℝ) : Scalar :=
  fun x u => f A B x u / P d δ x u

/-- Factoring out one power of the abscissa keeps the quotient regular at zero. -/
def slopeCoeff (d : ℕ) (A B : ℝ → ℝ) (δ : ℝ) : Scalar :=
  fun x u => (3 / 2 * x * abel A B (t x) u) / P d δ x u

/-- Restoring coefficient of the normalized vertical component. -/
def a (d : ℕ) (A B : ℝ → ℝ) (δ ε : ℝ) : Scalar :=
  fun x y => 1 - ε / 2 * slopeCoeff d A B δ x (scale ε x y)

def normalized (d : ℕ) (A B : ℝ → ℝ) (δ ε : ℝ) : Field :=
  fun z => (z.2, -(a d A B δ ε z.1 z.2 * z.1))

def speed (d : ℕ) (κ δ ε ρ τ : ℝ) : Scalar :=
  fun x y => factor κ ε ρ τ x y * P d δ x (scale ε x y)

/-- Clockwise angular velocity at a point of the punctured plane. -/
def angularSpeed (V : Field) (z : Plane) : ℝ :=
  (z.2 * (V z).1 - z.1 * (V z).2) / (z.1 ^ 2 + z.2 ^ 2)

variable {d : ℕ} {A B : ℝ → ℝ} {κ δ ε ρ τ : ℝ}

theorem m_bounds (d : ℕ) : 3 * d + 1 ≤ 2 * m d ∧ 2 * m d ≤ 3 * d + 2 := by
  unfold m
  omega

theorem S_pos (v : ℝ) : 0 < S v := by
  unfold S
  nlinarith [sq_nonneg (v + 1 / 2)]

theorem P_ge_one (d : ℕ) (hδ : 0 ≤ δ) (x u : ℝ) : 1 ≤ P d δ x u := by
  unfold P
  exact le_add_of_nonneg_right (by positivity)

theorem P_pos (d : ℕ) (hδ : 0 ≤ δ) (x u : ℝ) : 0 < P d δ x u :=
  zero_lt_one.trans_le (P_ge_one d hδ x u)

theorem factor_pos (κ ε τ : ℝ) (hρ : 0 < ρ) (x y : ℝ) : 0 < factor κ ε ρ τ x y :=
  mul_pos (by positivity) (S_pos _)

theorem speed_pos (d : ℕ) (κ ε τ : ℝ) (hδ : 0 ≤ δ) (hρ : 0 < ρ) (x y : ℝ) :
    0 < speed d κ δ ε ρ τ x y :=
  mul_pos (factor_pos κ ε τ hρ x y) (P_pos d hδ x _)

theorem field_reversible (d : ℕ) (A B : ℝ → ℝ) (κ δ ε ρ τ : ℝ) :
    reversible (field d A B κ δ ε ρ τ) := by
  intro x y
  simp [field, factor, scale]

theorem normalized_reversible (d : ℕ) (A B : ℝ → ℝ) (δ ε : ℝ) :
    reversible (normalized d A B δ ε) := by
  intro x y
  simp [normalized, a, scale]

theorem slope_eq_mul (d : ℕ) (A B : ℝ → ℝ) (δ x u : ℝ) :
    slope d A B δ x u = x * slopeCoeff d A B δ x u := by
  unfold slope slopeCoeff f
  ring

theorem normalized_snd (d : ℕ) (A B : ℝ → ℝ) (δ ε x y : ℝ) :
    (normalized d A B δ ε (x, y)).2 =
      -x + ε / 2 * slope d A B δ x (scale ε x y) := by
  rw [slope_eq_mul]
  simp only [normalized, a]
  ring

theorem Q_eq_neg (d : ℕ) (A B : ℝ → ℝ) (ε : ℝ) (hδ : 0 ≤ δ) (x y : ℝ) :
    Q d A B δ ε x (scale ε x y) =
      -P d δ x (scale ε x y) * (a d A B δ ε x y * x) := by
  rw [neg_mul, ← mul_neg]
  change _ = P d δ x (scale ε x y) * (normalized d A B δ ε (x, y)).2
  rw [normalized_snd]
  unfold Q slope
  have hp := (P_pos d hδ x (scale ε x y)).ne'
  field_simp

/-- The polynomial field is the normalized field multiplied by the full speed. -/
theorem field_eq_smul_normalized (d : ℕ) (A B : ℝ → ℝ) (κ ε ρ τ : ℝ)
    (hδ : 0 ≤ δ) (z : Plane) :
    field d A B κ δ ε ρ τ z = speed d κ δ ε ρ τ z.1 z.2 • normalized d A B δ ε z := by
  rcases z with ⟨x, y⟩
  apply Prod.ext
  · simp only [field, speed, Prod.smul_fst, normalized, smul_eq_mul]
    ring
  · simp only [field, speed, Prod.smul_snd, normalized, smul_eq_mul, Q_eq_neg d A B ε hδ]
    ring

theorem field_fst_ne_zero (d : ℕ) (A B : ℝ → ℝ) (κ ε τ : ℝ) (hδ : 0 ≤ δ)
    (hρ : 0 < ρ) (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    (field d A B κ δ ε ρ τ (x, y)).1 ≠ 0 :=
  mul_ne_zero (factor_pos κ ε τ hρ x y).ne' (mul_ne_zero hy (P_pos d hδ x _).ne')

/-- The terms containing the unperturbed rotation cancel exactly. -/
theorem radial_identity (d : ℕ) (A B : ℝ → ℝ) (κ δ ε ρ τ x y : ℝ) :
    2 * (x * (field d A B κ δ ε ρ τ (x, y)).1 + y * (field d A B κ δ ε ρ τ (x, y)).2) =
      ε * factor κ ε ρ τ x y * y * f A B x (scale ε x y) := by
  simp only [field, Q]
  ring

theorem scale_rate (d : ℕ) (A B : ℝ → ℝ) (κ ρ τ : ℝ) (hδ : 0 ≤ δ) (hε : ε ≠ 0)
    (x y : ℝ) :
    2 * (x * (field d A B κ δ ε ρ τ (x, y)).1 + y * (field d A B κ δ ε ρ τ (x, y)).2) / ε =
      (field d A B κ δ ε ρ τ (x, y)).1 * slope d A B δ x (scale ε x y) := by
  rw [radial_identity]
  simp only [field, slope]
  have hp := (P_pos d hδ x (scale ε x y)).ne'
  field_simp

section Degree

private theorem degConstant (c : ℝ) (n : ℕ) : Deg 1 n (fun _ _ => c) :=
  (Deg.const c).mono (Nat.zero_le _)

private theorem degPower {n : ℕ} {g : Scalar} (hg : Deg 1 n g) (k : ℕ) :
    Deg 1 (n * k) (fun x y => g x y ^ k) := by
  induction k with
  | zero => simpa only [pow_zero, Nat.mul_zero] using (Deg.const (k := 1) (1 : ℝ))
  | succ k ih =>
    rw [Nat.mul_succ]
    simp only [pow_succ]
    exact ih.mul hg

private theorem degSub {n : ℕ} {g h : Scalar} (hg : Deg 1 n g) (hh : Deg 1 n h) :
    Deg 1 n (fun x y => g x y - h x y) := by
  have hn : Deg 1 n (fun x y => -h x y) := by
    simpa only [Nat.zero_add, neg_one_mul] using (Deg.const (-1)).mul hh
  simpa only [sub_eq_add_neg] using hg.add hn

private theorem degDiv {n : ℕ} {g : Scalar} (hg : Deg 1 n g) (c : ℝ) :
    Deg 1 n (fun x y => g x y / c) := by
  simpa only [div_eq_mul_inv, Nat.add_zero] using hg.mul (Deg.const c⁻¹)

private theorem degScale (ε : ℝ) : Deg 1 2 (scale ε) :=
  degDiv (degSub ((degPower Deg.fst 2).add (degPower Deg.snd 2)) (degConstant 1 2)) ε

private theorem degT : Deg 1 3 (fun x _ => t x) :=
  degDiv ((degConstant 1 3).add (degPower Deg.fst 3)) 2

/-- Substitution of the cubic time change triples the degree bound. -/
private theorem degPolyT (hA : Poly d A) : Deg 1 (3 * d) (fun x _ => A (t x)) := by
  obtain ⟨p, hp, heval⟩ := hA
  simp only [heval]
  refine Polynomial.induction_with_natDegree_le
    (fun q : Polynomial ℝ => Deg 1 (3 * d) (fun x _ => q.eval (t x))) d ?_ ?_ ?_ p hp
  · simpa using degConstant 0 (3 * d)
  · intro i c _ hi
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    exact ((Deg.const c).mul (degPower degT i)).mono (by omega)
  · intro p q _ _ hip hiq
    simp only [Polynomial.eval_add]
    exact hip.add hiq

private theorem degF (hA : Poly d A) (hB : Poly d B) (ε : ℝ) :
    Deg 1 (3 * d + 8) (fun x y => f A B x (scale ε x y)) := by
  have h₃ := (degPolyT hA).mul (degPower (degScale ε) 3)
  have h₂ := (degPolyT hB).mul (degPower (degScale ε) 2)
  have hab := h₃.add (h₂.mono (by omega))
  exact (((Deg.const (3 / 2)).mul (degPower Deg.fst 2)).mul hab).mono (by omega)

private theorem degP (d : ℕ) (δ ε : ℝ) :
    Deg 1 (3 * d + 10) (fun x y => P d δ x (scale ε x y)) := by
  have hx := (degConstant 1 2).add (degPower Deg.fst 2)
  have hu := (degConstant 1 4).add (degPower (degScale ε) 2)
  have h := ((Deg.const δ).mul (degPower hx (m d))).mul (degPower hu 2)
  exact (degConstant 1 _).add (h.mono (by have := (m_bounds d).2; omega))

private theorem degFactor (κ ε ρ τ : ℝ) : Deg 1 8 (factor κ ε ρ τ) := by
  have hy := (degConstant (ρ ^ 2) 2).add (degPower Deg.snd 2)
  have hv := ((Deg.const κ).mul (Deg.fst.add (degConstant τ 1))).mul (degScale ε)
  exact hy.mul (((degConstant 1 6).add (hv.mono (by decide))).add (degPower hv 2))

/-- The time factors contribute eight degrees. The two unscaled components
have degree at most three times the input degree plus eleven. -/
theorem field_degree (hA : Poly d A) (hB : Poly d B) (κ δ ε ρ τ : ℝ) :
    FieldDeg (3 * d + 19) (field d A B κ δ ε ρ τ) := by
  have hP := degP d δ ε
  have hfactor := degFactor κ ε ρ τ
  have hx : Deg 1 1 (fun x _ => -x) := by
    simpa only [neg_one_mul] using (Deg.const (-1)).mul (Deg.fst (k := 1))
  have hQ := (hx.mul hP).add (((Deg.const (ε / 2)).mul (degF hA hB ε)).mono (by omega))
  exact ⟨(hfactor.mul (Deg.snd.mul hP)).mono (by omega), (hfactor.mul hQ).mono (by omega)⟩

end Degree

section Growth

/-- A power of the larger of one and the absolute value is controlled
by a polynomial weight of at least the same degree. -/
private theorem weight_bound (x : ℝ) {n k : ℕ} (hn : n ≤ 2 * k) :
    (max 1 |x|) ^ n ≤ (1 + x ^ 2) ^ k := by
  have hs : (max 1 |x|) ^ 2 ≤ 1 + x ^ 2 := by
    rcases le_total 1 |x| with h | h
    · rw [max_eq_right h, sq_abs]
      linarith
    · rw [max_eq_left h, one_pow]
      exact le_add_of_nonneg_right (sq_nonneg _)
  calc
    _ ≤ (max 1 |x|) ^ (2 * k) := pow_le_pow_right₀ (le_max_left _ _) hn
    _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (sq_nonneg _) hs _

private theorem abs_t_le (x : ℝ) : |t x| ≤ (max 1 |x|) ^ 3 := by
  have h1 : (1 : ℝ) ≤ (max 1 |x|) ^ 3 := one_le_pow₀ (le_max_left _ _)
  have hx := pow_le_pow_left₀ (abs_nonneg x) (le_max_right (1 : ℝ) |x|) 3
  unfold t
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h := abs_add_le (1 : ℝ) (x ^ 3)
  rw [abs_one, abs_pow] at h
  linarith

/-- The extra power of the abscissa fits in the weight even when the
input degree is odd. The constant is obtained from the coefficients. -/
private theorem weighted_poly_bound (hA : Poly d A) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, |x * A (t x)| ≤ K * (1 + x ^ 2) ^ m d := by
  obtain ⟨p, hp, heval⟩ := hA
  let c := ∑ i ∈ Finset.range (d + 1), |p.coeff i|
  have hc : 0 ≤ c := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨c + 1, by positivity, fun x => ?_⟩
  rw [heval, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ Finset.range (d + 1), |x * (p.coeff i * t x ^ i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ c * (1 + x ^ 2) ^ m d := by
      unfold c
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      have hn : 3 * i + 1 ≤ 2 * m d := by
        have := (m_bounds d).1
        omega
      rw [abs_mul, abs_mul, abs_pow, mul_left_comm, mul_comm |x|]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      calc
        _ ≤ ((max 1 |x|) ^ 3) ^ i * max 1 |x| :=
          mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (abs_t_le x) _) (le_max_right _ _)
            (abs_nonneg _) (by positivity)
        _ = (max 1 |x|) ^ (3 * i + 1) := by rw [pow_succ _ (3 * i), pow_mul]
        _ ≤ _ := weight_bound x hn
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

private theorem abs_u_pow_le (u : ℝ) {k : ℕ} (hk : k ≤ 4) : |u ^ k| ≤ (1 + u ^ 2) ^ 2 := by
  rw [abs_pow]
  exact (pow_le_pow_left₀ (abs_nonneg u) (le_max_right (1 : ℝ) |u|) k).trans
    (weight_bound u hk)

/-- The numerator with one power of the abscissa removed has exactly
the growth allowed by the two weights in the denominator. -/
private theorem weighted_abel_bound (hA : Poly d A) (hB : Poly d B) :
    ∃ K : ℝ, 0 < K ∧ ∀ x u : ℝ, |x * abel A B (t x) u| ≤
      K * (1 + x ^ 2) ^ m d * (1 + u ^ 2) ^ 2 := by
  obtain ⟨c, hc, hA'⟩ := weighted_poly_bound hA
  obtain ⟨b, hb, hB'⟩ := weighted_poly_bound hB
  refine ⟨c + b, by positivity, fun x u => ?_⟩
  unfold abel
  rw [mul_add, ← mul_assoc, ← mul_assoc x (B _), add_mul, add_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul (x * A _), abs_mul (x * B _)]
  exact add_le_add
    (mul_le_mul (hA' x) (abs_u_pow_le u (by decide)) (abs_nonneg _) (by positivity))
    (mul_le_mul (hB' x) (abs_u_pow_le u (by decide)) (abs_nonneg _) (by positivity))

/-- A uniform bound on the regular coefficient of the slope, including at zero. -/
theorem slopeCoeff_bound (hA : Poly d A) (hB : Poly d B) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x u : ℝ, |slopeCoeff d A B δ x u| ≤ C := by
  obtain ⟨K, hK, h⟩ := weighted_abel_bound hA hB
  refine ⟨3 / 2 * K / δ, by positivity, fun x u => ?_⟩
  have hp := P_pos d hδ.le x u
  unfold slopeCoeff
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, mul_assoc, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
  calc
    _ ≤ 3 / 2 * (K * (1 + x ^ 2) ^ m d * (1 + u ^ 2) ^ 2) :=
      mul_le_mul_of_nonneg_left (h x u) (by norm_num)
    _ = 3 / 2 * K / δ * (δ * (1 + x ^ 2) ^ m d * (1 + u ^ 2) ^ 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

/-- Uniform linear control of the radial slope on the entire plane. -/
theorem slope_bound (hA : Poly d A) (hB : Poly d B) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x u : ℝ, |f A B x u / P d δ x u| ≤ C * |x| := by
  obtain ⟨C, hC, h⟩ := slopeCoeff_bound hA hB hδ
  refine ⟨C, hC, fun x u => ?_⟩
  change |slope d A B δ x u| ≤ _
  rw [slope_eq_mul, abs_mul, mul_comm C]
  exact mul_le_mul_of_nonneg_left (h x u) (abs_nonneg x)

/-- The same choice of small parameter works at every point. -/
theorem a_bounds (hA : Poly d A) (hB : Poly d B) (hδ : 0 < δ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, |ε| ≤ ε₀ → ∀ x y : ℝ,
      1 / 2 ≤ a d A B δ ε x y ∧ a d A B δ ε x y ≤ 3 / 2 := by
  obtain ⟨C, hC, h⟩ := slopeCoeff_bound hA hB hδ
  refine ⟨1 / C, by positivity, fun ε hε x y => ?_⟩
  have hmul : |ε| * C ≤ 1 := (le_div_iff₀ hC).mp hε
  have hterm : |ε / 2 * slopeCoeff d A B δ x (scale ε x y)| ≤ 1 / 2 := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (mul_le_mul_of_nonneg_left (h x (scale ε x y))
      (by positivity : 0 ≤ |ε| / 2)).trans (by linarith)
  unfold a
  constructor <;> linarith [(abs_le.mp hterm).1, (abs_le.mp hterm).2]

end Growth

section AngularSpeed

theorem normalized_norm_le {z : Plane}
    (ha : 1 / 2 ≤ a d A B δ ε z.1 z.2 ∧ a d A B δ ε z.1 z.2 ≤ 3 / 2) :
    ‖normalized d A B δ ε z‖ ≤ 3 / 2 * ‖z‖ := by
  have ha₀ : 0 ≤ a d A B δ ε z.1 z.2 := by linarith [ha.1]
  rw [norm_prod_le_iff]
  constructor
  · change ‖z.2‖ ≤ _
    linarith [norm_snd_le z, norm_nonneg z]
  · change ‖-(a d A B δ ε z.1 z.2 * z.1)‖ ≤ _
    rw [norm_neg, norm_mul, Real.norm_eq_abs, abs_of_nonneg ha₀]
    exact mul_le_mul ha.2 (norm_fst_le z) (norm_nonneg _) (by norm_num)

private theorem radius_sq_pos {z : Plane} (hz : z ≠ 0) : 0 < z.1 ^ 2 + z.2 ^ 2 := by
  by_cases hx : z.1 = 0
  · have hy : z.2 ≠ 0 := fun hy => hz (Prod.ext hx hy)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy)
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)

theorem angularSpeed_normalized (d : ℕ) (A B : ℝ → ℝ) (δ ε : ℝ) (z : Plane) :
    angularSpeed (normalized d A B δ ε) z =
      (a d A B δ ε z.1 z.2 * z.1 ^ 2 + z.2 ^ 2) / (z.1 ^ 2 + z.2 ^ 2) := by
  simp only [angularSpeed, normalized]
  ring

/-- The clockwise angular velocity is a weighted mean of the coefficient and one. -/
theorem angularSpeed_bounds {z : Plane} (hz : z ≠ 0)
    (ha : 1 / 2 ≤ a d A B δ ε z.1 z.2 ∧ a d A B δ ε z.1 z.2 ≤ 3 / 2) :
    1 / 2 ≤ angularSpeed (normalized d A B δ ε) z ∧
      angularSpeed (normalized d A B δ ε) z ≤ 3 / 2 := by
  rw [angularSpeed_normalized, le_div_iff₀ (radius_sq_pos hz), div_le_iff₀ (radius_sq_pos hz)]
  constructor
  · linarith [mul_le_mul_of_nonneg_right ha.1 (sq_nonneg z.1), sq_nonneg z.2]
  · linarith [mul_le_mul_of_nonneg_right ha.2 (sq_nonneg z.1), sq_nonneg z.2]

/-- Global linear growth and angular bounds hold simultaneously for small ε. -/
theorem normalized_bounds (hA : Poly d A) (hB : Poly d B) (hδ : 0 < δ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, |ε| ≤ ε₀ → ∀ z : Plane,
      ‖normalized d A B δ ε z‖ ≤ 3 / 2 * ‖z‖ ∧
      (z ≠ 0 → 1 / 2 ≤ angularSpeed (normalized d A B δ ε) z ∧
        angularSpeed (normalized d A B δ ε) z ≤ 3 / 2) := by
  obtain ⟨ε₀, h₀, h⟩ := a_bounds hA hB hδ
  exact ⟨ε₀, h₀, fun ε hε z =>
    ⟨normalized_norm_le (h ε hε z.1 z.2), fun hz => angularSpeed_bounds hz (h ε hε z.1 z.2)⟩⟩

theorem angularSpeed_field (d : ℕ) (A B : ℝ → ℝ) (κ ε ρ τ : ℝ) (hδ : 0 ≤ δ) (z : Plane) :
    angularSpeed (field d A B κ δ ε ρ τ) z =
      speed d κ δ ε ρ τ z.1 z.2 * angularSpeed (normalized d A B δ ε) z := by
  unfold angularSpeed
  rw [field_eq_smul_normalized d A B κ ε ρ τ hδ z, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, smul_eq_mul]
  ring

end AngularSpeed

section Regularity

private theorem degContDiff {n : ℕ} {g : Scalar} (hg : Deg 1 n g) (r : WithTop ℕ∞) :
    ContDiff ℝ r (fun z : Plane => g z.1 z.2) := by
  induction hg with
  | const => exact contDiff_const
  | fst => exact contDiff_fst
  | snd => exact contDiff_snd
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂
  | mul _ _ ih₁ ih₂ => exact ih₁.mul ih₂
  | mono _ _ ih => exact ih

theorem field_contDiff (hA : Poly d A) (hB : Poly d B) (κ δ ε ρ τ : ℝ) (r : WithTop ℕ∞) :
    ContDiff ℝ r (field d A B κ δ ε ρ τ) := by
  obtain ⟨h₁, h₂⟩ := field_degree hA hB κ δ ε ρ τ
  exact (degContDiff h₁ r).prodMk (degContDiff h₂ r)

theorem speed_contDiff (d : ℕ) (κ δ ε ρ τ : ℝ) (r : WithTop ℕ∞) :
    ContDiff ℝ r (fun z : Plane => speed d κ δ ε ρ τ z.1 z.2) :=
  (degContDiff (degFactor κ ε ρ τ) r).mul (degContDiff (degP d δ ε) r)

theorem normalized_contDiff (hA : Poly d A) (hB : Poly d B) (hδ : 0 ≤ δ) (ε : ℝ)
    (r : WithTop ℕ∞) : ContDiff ℝ r (normalized d A B δ ε) := by
  have hs := (degContDiff (degF hA hB ε) r).div (degContDiff (degP d δ ε) r)
    (fun z => (P_pos d hδ z.1 (scale ε z.1 z.2)).ne')
  have heq : normalized d A B δ ε = fun z : Plane =>
      (z.2, -z.1 + ε / 2 * slope d A B δ z.1 (scale ε z.1 z.2)) := by
    funext z
    exact Prod.ext rfl (normalized_snd d A B δ ε z.1 z.2)
  rw [heq]
  exact contDiff_snd.prodMk (contDiff_fst.neg.add (contDiff_const.mul hs))

end Regularity

section RadialDerivative

variable {z : ℝ → Plane} {s : ℝ}

private theorem hasDerivAt_scale (ε : ℝ) {v : Plane} (hz : HasDerivAt z v s) :
    HasDerivAt (fun r => scale ε (z r).1 (z r).2)
      (2 * ((z s).1 * v.1 + (z s).2 * v.2) / ε) s := by
  have hx : HasDerivAt (fun r => (z r).1) v.1 s :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := z s)).comp_hasDerivAt s hz
  have hy : HasDerivAt (fun r => (z r).2) v.2 s :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := z s)).comp_hasDerivAt s hz
  convert ((((hx.fun_pow 2).add (hy.fun_pow 2)).sub_const 1).div_const ε) using 1
  · rfl
  · norm_num
    ring

/-- Along the polynomial field, the derivative of the scaled radius is
the horizontal velocity times the slope, also at a vertical tangent. -/
theorem hasDerivAt_scale_field (hδ : 0 ≤ δ) (hε : ε ≠ 0)
    (hz : HasDerivAt z (field d A B κ δ ε ρ τ (z s)) s) :
    HasDerivAt (fun r => scale ε (z r).1 (z r).2)
      ((field d A B κ δ ε ρ τ (z s)).1 * slope d A B δ (z s).1 (scale ε (z s).1 (z s).2)) s := by
  rw [← scale_rate d A B κ ρ τ hδ hε (z s).1 (z s).2]
  exact hasDerivAt_scale ε hz

theorem hasDerivAt_scale_normalized (hε : ε ≠ 0)
    (hz : HasDerivAt z (normalized d A B δ ε (z s)) s) :
    HasDerivAt (fun r => scale ε (z r).1 (z r).2)
      ((z s).2 * slope d A B δ (z s).1 (scale ε (z s).1 (z s).2)) s := by
  convert hasDerivAt_scale ε hz using 1
  rw [normalized_snd d A B δ ε (z s).1 (z s).2]
  simp only [normalized]
  field_simp
  ring

/-- On either open half-plane a graph tangent to the polynomial field
gives a solution of the scalar equation in the abscissa. -/
theorem hasDerivAt_scale_graph (hδ : 0 ≤ δ) (hε : ε ≠ 0) (hρ : 0 < ρ)
    {x : ℝ} {y : ℝ → ℝ} (hy : y x ≠ 0)
    (hdy : HasDerivAt y ((field d A B κ δ ε ρ τ (x, y x)).2 /
      (field d A B κ δ ε ρ τ (x, y x)).1) x) :
    HasDerivAt (fun r => scale ε r (y r)) (slope d A B δ x (scale ε x (y x))) x := by
  let v := field d A B κ δ ε ρ τ (x, y x)
  have hv : v.1 ≠ 0 := field_fst_ne_zero d A B κ ε τ hδ hρ x hy
  have hr : 2 * (x * v.1 + y x * v.2) / ε = v.1 * slope d A B δ x (scale ε x (y x)) :=
    scale_rate d A B κ ρ τ hδ hε x (y x)
  have heq : 2 * (x * 1 + y x * (v.2 / v.1)) / ε = slope d A B δ x (scale ε x (y x)) := by
    calc
      _ = (2 * (x * v.1 + y x * v.2) / ε) / v.1 := by field_simp
      _ = _ := by rw [hr, mul_div_cancel_left₀ _ hv]
  rw [← heq]
  exact hasDerivAt_scale ε ((hasDerivAt_id' x).prodMk hdy)

end RadialDerivative

end Periodic.Center
