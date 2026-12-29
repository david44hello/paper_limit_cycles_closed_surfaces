-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
@[expose] public section
noncomputable section

/-!
# A polynomial field for a list of rational equations

The side equations and the side coordinates are arbitrary affine functions.
The degree estimates use no geometric assumptions on the sides. The one-form
is first defined with an independent scalar argument so it can also be
restricted to the polygon before substituting the annular coordinate.
-/

namespace Periodic.Polygon

variable {k p b c d : ℕ}

/-- Evaluation of a covector on a planar displacement. -/
def dot (a v : Plane) : ℝ := a.1 * v.1 + a.2 * v.2

/-- The continuous linear functional with the given two coefficients. -/
def dotMap (a : Plane) : Plane →L[ℝ] ℝ :=
  a.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + a.2 • ContinuousLinearMap.snd ℝ ℝ ℝ

@[simp] theorem dotMap_apply (a v : Plane) : dotMap a v = dot a v := rfl

/-- An affine equation together with the coefficients of its differential. -/
structure Affine where
  slope : Plane
  offset : ℝ

def Affine.eval (a : Affine) : Scalar := fun x y => dot a.slope (x, y) + a.offset

instance : CoeFun Affine (fun _ => Scalar) := ⟨Affine.eval⟩

private theorem deg_scale {f : Scalar} (a : ℝ) (hf : Deg k d f) :
    Deg k d (fun x y => a * f x y) := by
  simpa only [zero_add] using (Deg.const (k := k) a).mul hf

private theorem deg_sub {f g : Scalar} (hf : Deg k d f) (hg : Deg k d g) :
    Deg k d (fun x y => f x y - g x y) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add (deg_scale (-1) hg)

private theorem deg_sum (f : Fin k → Scalar) (hf : ∀ i, Deg 1 d (f i)) :
    Deg 1 d (fun x y => ∑ i, f i x y) := by
  suffices ∀ t : Finset (Fin k), Deg 1 d (fun x y => ∑ i ∈ t, f i x y) from this _
  intro t
  induction t using Finset.induction_on with
  | empty => simpa using (Deg.const (k := 1) 0).mono (Nat.zero_le d)
  | @insert i t hi ih =>
    simpa only [Finset.sum_insert hi] using (hf i).add ih

theorem Affine.deg (a : Affine) : Deg 1 1 a.eval :=
  ((deg_scale a.slope.1 (Deg.fst (k := 1))).add
    (deg_scale a.slope.2 (Deg.snd (k := 1)))).add
      ((Deg.const a.offset).mono (Nat.zero_le 1))

private theorem eq_at_origin_of_deg_zero {f : Scalar} (hf : Deg 1 d f) (hd : d = 0)
    (x y : ℝ) : f x y = f 0 0 := by
  induction hf with
  | const => rfl
  | fst | snd => omega
  | add _ _ ih₁ ih₂ => exact congrArg₂ (· + ·) (ih₁ hd) (ih₂ hd)
  | mul _ _ ih₁ ih₂ => exact congrArg₂ (· * ·) (ih₁ (by omega)) (ih₂ (by omega))
  | mono _ _ ih => exact ih (by omega)

private theorem exists_affine_of_deg_le_one {f : Scalar} (hf : Deg 1 d f) (hd : d ≤ 1) :
    ∃ a : Affine, f = a.eval := by
  induction hf with
  | const c => exact ⟨⟨0, c⟩, by funext x y; simp [Affine.eval, dot]⟩
  | fst => exact ⟨⟨(1, 0), 0⟩, by funext x y; simp [Affine.eval, dot]⟩
  | snd => exact ⟨⟨(0, 1), 0⟩, by funext x y; simp [Affine.eval, dot]⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨a, rfl⟩ := ih₁ hd
    obtain ⟨b, rfl⟩ := ih₂ hd
    refine ⟨⟨a.slope + b.slope, a.offset + b.offset⟩, ?_⟩
    funext x y
    simp [Affine.eval, dot]
    ring
  | @mul m n f g hf hg ih₁ ih₂ =>
    -- In a product of degree at most one at least one factor has degree zero.
    by_cases hm : m = 0
    · obtain ⟨a, rfl⟩ := ih₂ (by omega)
      refine ⟨⟨f 0 0 • a.slope, f 0 0 * a.offset⟩, ?_⟩
      funext x y
      rw [eq_at_origin_of_deg_zero hf hm x y]
      simp [Affine.eval, dot]
      ring
    · obtain ⟨a, rfl⟩ := ih₁ (by omega)
      refine ⟨⟨g 0 0 • a.slope, g 0 0 * a.offset⟩, ?_⟩
      funext x y
      rw [eq_at_origin_of_deg_zero hg (by omega) x y]
      simp [Affine.eval, dot]
      ring
  | mono _ _ ih => exact ih (by omega)

/-- Specifying the slopes and offset is equivalent to the degree-one condition. -/
theorem deg_one_iff_affine {f : Scalar} : Deg 1 1 f ↔ ∃ a : Affine, f = a.eval := by
  refine ⟨fun hf => exists_affine_of_deg_le_one hf le_rfl, ?_⟩
  rintro ⟨a, rfl⟩
  exact a.deg

theorem Affine.hasFDerivAt (a : Affine) (z : Plane) :
    HasFDerivAt (fun w : Plane => a w.1 w.2) (dotMap a.slope) z :=
  ((dotMap a.slope).hasFDerivAt (x := z)).add_const a.offset

theorem Affine.hasDerivAt (a : Affine) {γ : ℝ → Plane} {v : Plane} {t : ℝ}
    (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun r => a (γ r).1 (γ r).2) (dot a.slope v) t :=
  (a.hasFDerivAt (γ t)).comp_hasDerivAt t hγ

variable (L s : Fin k → Affine)

/-- Product of the affine side equations. -/
def H : Scalar := fun x y => ∏ i, L i x y

/-- Omitting a factor keeps this polynomial meaningful on the side itself. -/
def W (i : Fin k) : Scalar := fun x y => ∏ j ∈ Finset.univ.erase i, L j x y

private theorem deg_affine_prod (t : Finset (Fin k)) :
    Deg 1 t.card (fun x y => ∏ i ∈ t, L i x y) := by
  induction t using Finset.induction_on with
  | empty => simpa using Deg.const (k := 1) 1
  | @insert i t hi ih =>
    simpa only [Finset.card_insert_of_notMem hi, Finset.prod_insert hi, Nat.add_comm 1]
      using (L i).deg.mul ih

theorem deg_H : Deg 1 k (H L) := by
  unfold H
  simpa using deg_affine_prod L Finset.univ

theorem deg_W (i : Fin k) : Deg 1 (k - 1) (W L i) := by
  unfold W
  simpa [Finset.card_erase_of_mem] using deg_affine_prod L (Finset.univ.erase i)

/-- Each summand differentiates one factor and leaves all the others intact. -/
def gradH : Field := fun z => ∑ i, W L i z.1 z.2 • (L i).slope

private theorem fieldDeg_sum_smul (f : Fin k → Scalar) (v : Fin k → Plane)
    (hf : ∀ i, Deg 1 d (f i)) :
    FieldDeg d (fun z => ∑ i, f i z.1 z.2 • v i) := by
  have coord (a : Fin k → ℝ) : Deg 1 d (fun x y => ∑ i, f i x y * a i) :=
    deg_sum (fun i x y => f i x y * a i) fun i => (hf i).mul (Deg.const (a i))
  simp only [FieldDeg, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  exact ⟨coord (fun i => (v i).1), coord (fun i => (v i).2)⟩

theorem fieldDeg_gradH : FieldDeg (k - 1) (gradH L) :=
  fieldDeg_sum_smul (W L) (fun i => (L i).slope) (deg_W L)

/-- The product rule holds even at vertices where several factors vanish. -/
theorem hasFDerivAt_H (z : Plane) :
    HasFDerivAt (fun w : Plane => H L w.1 w.2) (dotMap (gradH L z)) z := by
  refine (HasFDerivAt.finsetProd (u := Finset.univ)
    (g := fun i (w : Plane) => L i w.1 w.2) (g' := fun i => dotMap (L i).slope)
    (fun i _ => (L i).hasFDerivAt z)).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp only [sum_apply, smul_apply, dotMap_apply,
    dot, gradH, W, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Chain rule for the product along a differentiable planar curve. -/
theorem hasDerivAt_H {γ : ℝ → Plane} {v : Plane} {t : ℝ} (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun r => H L (γ r).1 (γ r).2) (dot (gradH L (γ t)) v) t :=
  (hasFDerivAt_H L (γ t)).comp_hasDerivAt t hγ

/-! ## Weighted substitution and perturbation of the last equation -/

variable (P B C : Fin k → Scalar) (δ ε : ℝ)

/-- The scalar coordinate used in the planar field. -/
def u : Scalar := fun x y => (H L x y - δ) / ε

theorem deg_u : Deg 1 k (u L δ ε) := by
  unfold u
  simpa only [div_eq_mul_inv, Nat.add_zero] using
    (deg_sub (deg_H L) ((Deg.const δ).mono (Nat.zero_le k))).mul (Deg.const ε⁻¹)

theorem hasDerivAt_u {γ : ℝ → Plane} {v : Plane} {t : ℝ} (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun r => u L δ ε (γ r).1 (γ r).2) (dot (gradH L (γ t)) v / ε) t :=
  ((hasDerivAt_H L hγ).sub_const δ).div_const ε

/-- Replacing the arguments by polynomials of their assigned weights preserves
the degree bound, including when the second argument has weight zero. -/
theorem deg_subst {m : ℕ} {Q f g : Scalar} (hQ : Deg k d Q)
    (hf : Deg m 1 f) (hg : Deg m k g) :
    Deg m d (fun x y => Q (f x y) (g x y)) := by
  induction hQ with
  | const a => exact Deg.const a
  | fst => exact hf
  | snd => exact hg
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂
  | mul _ _ ih₁ ih₂ => exact ih₁.mul ih₂
  | mono _ h ih => exact ih.mono h

theorem deg_subst_side (i : Fin k) {Q : Scalar} (hQ : Deg k d Q) :
    Deg 1 d (fun x y => Q (s i x y) (u L δ ε x y)) :=
  deg_subst hQ (s i).deg (deg_u L δ ε)

/-- Adding a constant to the last rational equation changes only its numerator. -/
def perturbLast (lam : ℝ) (i : Fin k) : Scalar :=
  if i.val + 1 = k then fun t r => P i t r + lam * B i t r else P i

theorem perturbLast_eq_of_lt (lam : ℝ) (i : Fin k) (hi : i.val + 1 < k) :
    perturbLast P B lam i = P i :=
  ite_eq_right hi.ne

theorem perturbLast_div (lam : ℝ) (i : Fin k) (hi : i.val + 1 = k)
    (t r : ℝ) (hB : B i t r ≠ 0) :
    perturbLast P B lam i t r / B i t r = P i t r / B i t r + lam := by
  rw [perturbLast, ite_eq_left hi, add_div, mul_div_cancel_right₀ _ hB]

theorem deg_perturbLast {P B : Fin k → Scalar} (lam : ℝ)
    (hP : ∀ i, Deg k p (P i)) (hB : ∀ i, Deg k b (B i)) (i : Fin k) :
    Deg k (max p b) (perturbLast P B lam i) := by
  have hp := (hP i).mono (le_max_left p b)
  unfold perturbLast
  split
  · exact hp.add (deg_scale lam ((hB i).mono (le_max_right p b)))
  · exact hp

/-! ## The denominator, one-form and planar vector field -/

/-- The common summand with either the numerator or the denominator in place of P. -/
def sideTerm (i : Fin k) (z : Plane) (r : ℝ) : ℝ :=
  W L i z.1 z.2 * C i (s i z.1 z.2) r * P i (s i z.1 z.2) r

def D (z : Plane) (r : ℝ) : ℝ := ∑ i, sideTerm L s B C i z r

/-- Coefficients of the one-form before division by the common denominator. -/
def omega (z : Plane) (r : ℝ) : Plane := ∑ i, sideTerm L s P C i z r • (s i).slope

def alpha (z : Plane) (r : ℝ) : Plane := (D L s B C z r)⁻¹ • omega L s P C z r

/-- The covector annihilating the velocity of the field. -/
def normal : Field := fun z =>
  let r := u L δ ε z.1 z.2
  D L s B C z r • gradH L z - ε • omega L s P C z r

/-- Both choices of orientation for the quarter-turn are allowed. -/
def J (clockwise : Bool) (v : Plane) : Plane :=
  if clockwise then (v.2, -v.1) else (-v.2, v.1)

def vectorField (clockwise : Bool) : Field :=
  fun z => J clockwise (normal L s P B C δ ε z)

section Degrees

variable {P B C : Fin k → Scalar}

theorem deg_sideTerm (hP : ∀ i, Deg k p (P i)) (hC : ∀ i, Deg k c (C i)) (i : Fin k) :
    Deg 1 (k - 1 + c + p) (fun x y => sideTerm L s P C i (x, y) (u L δ ε x y)) :=
  ((deg_W L i).mul (deg_subst_side L s δ ε i (hC i))).mul (deg_subst_side L s δ ε i (hP i))

theorem deg_D (hB : ∀ i, Deg k b (B i)) (hC : ∀ i, Deg k c (C i)) :
    Deg 1 (k - 1 + c + b) (fun x y => D L s B C (x, y) (u L δ ε x y)) :=
  deg_sum _ (deg_sideTerm L s δ ε hB hC)

theorem fieldDeg_omega (hP : ∀ i, Deg k p (P i)) (hC : ∀ i, Deg k c (C i)) :
    FieldDeg (k - 1 + c + p) (fun z => omega L s P C z (u L δ ε z.1 z.2)) :=
  fieldDeg_sum_smul _ (fun i => (s i).slope) (deg_sideTerm L s δ ε hP hC)

/-- After extracting the common degree of W times C, the two terms contribute
the degree of B times the gradient and the degree of P, respectively. -/
theorem fieldDeg_normal (hP : ∀ i, Deg k p (P i)) (hB : ∀ i, Deg k b (B i))
    (hC : ∀ i, Deg k c (C i)) :
    FieldDeg (k - 1 + c + max p (k - 1 + b)) (normal L s P B C δ ε) := by
  have hd := deg_D L s δ ε hB hC
  have hg := fieldDeg_gradH L
  have hw := fieldDeg_omega L s δ ε hP hC
  have h₁ : k - 1 + c + b + (k - 1) ≤ k - 1 + c + max p (k - 1 + b) := by omega
  have h₂ : k - 1 + c + p ≤ k - 1 + c + max p (k - 1 + b) := by omega
  exact ⟨deg_sub ((hd.mul hg.1).mono h₁) (deg_scale ε (hw.1.mono h₂)),
         deg_sub ((hd.mul hg.2).mono h₁) (deg_scale ε (hw.2.mono h₂))⟩

private theorem deg_neg {f : Scalar} (hf : Deg 1 d f) :
    Deg 1 d (fun x y => -f x y) := by
  simpa only [neg_one_mul] using deg_scale (-1) hf

variable (clockwise : Bool)

theorem fieldDeg_vectorField (hP : ∀ i, Deg k p (P i)) (hB : ∀ i, Deg k b (B i))
    (hC : ∀ i, Deg k c (C i)) :
    FieldDeg (k - 1 + c + max p (k - 1 + b)) (vectorField L s P B C δ ε clockwise) := by
  have hn := fieldDeg_normal L s δ ε hP hB hC
  cases clockwise
  · exact ⟨deg_neg hn.2, hn.1⟩
  · exact ⟨hn.2, deg_neg hn.1⟩

/-- Denominators of either sign are handled by taking C equal to B. -/
theorem fieldDeg_general (hP : ∀ i, Deg k p (P i)) (hB : ∀ i, Deg k b (B i)) :
    FieldDeg (k - 1 + b + max p (k - 1 + b)) (vectorField L s P B B δ ε clockwise) :=
  fieldDeg_vectorField L s δ ε clockwise hP hB hB

/-- For positive denominators one may take C equal to one. The degree
estimate itself is algebraic and holds without the positivity hypothesis. -/
theorem fieldDeg_positive (hP : ∀ i, Deg k p (P i)) (hB : ∀ i, Deg k b (B i)) :
    FieldDeg (k - 1 + max p (k - 1 + b)) (vectorField L s P B 1 δ ε clockwise) :=
  fieldDeg_vectorField L s δ ε clockwise hP hB (C := 1) (c := 0) (fun _ => Deg.const 1)

private theorem max_perturb (k p b : ℕ) :
    max (max p b) (k - 1 + b) = max p (k - 1 + b) := by omega

theorem fieldDeg_general_perturbLast (lam : ℝ)
    (hP : ∀ i, Deg k p (P i)) (hB : ∀ i, Deg k b (B i)) :
    FieldDeg (k - 1 + b + max p (k - 1 + b))
      (vectorField L s (perturbLast P B lam) B B δ ε clockwise) := by
  simpa only [max_perturb] using
    fieldDeg_general L s δ ε clockwise (deg_perturbLast lam hP hB) hB

theorem fieldDeg_positive_perturbLast (lam : ℝ)
    (hP : ∀ i, Deg k p (P i)) (hB : ∀ i, Deg k b (B i)) :
    FieldDeg (k - 1 + max p (k - 1 + b))
      (vectorField L s (perturbLast P B lam) B 1 δ ε clockwise) := by
  simpa only [max_perturb] using
    fieldDeg_positive L s δ ε clockwise (deg_perturbLast lam hP hB) hB

end Degrees

/-! ## The equation along the field -/

theorem dot_smul_left (a : ℝ) (v w : Plane) : dot (a • v) w = a * dot v w := by
  simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem dot_sub_left (a b v : Plane) : dot (a - b) v = dot a v - dot b v := by
  simp only [dot, Prod.fst_sub, Prod.snd_sub]
  ring

theorem dot_J (clockwise : Bool) (v : Plane) : dot v (J clockwise v) = 0 := by
  cases clockwise <;> simp [dot, J] <;> ring

theorem alpha_apply (z : Plane) (r : ℝ) (v : Plane) :
    dot (alpha L s P B C z r) v = dot (omega L s P C z r) v / D L s B C z r := by
  rw [alpha, dot_smul_left, div_eq_inv_mul]

section Trajectories

variable (clockwise : Bool)

theorem normal_orthogonal (z : Plane) :
    dot (normal L s P B C δ ε z) (vectorField L s P B C δ ε clockwise z) = 0 :=
  dot_J clockwise _

/-- The undivided identity holds at every point, including zeros of D. -/
theorem field_identity (z : Plane) :
    D L s B C z (u L δ ε z.1 z.2) * dot (gradH L z) (vectorField L s P B C δ ε clockwise z) =
      ε * dot (omega L s P C z (u L δ ε z.1 z.2)) (vectorField L s P B C δ ε clockwise z) := by
  have h := normal_orthogonal L s P B C δ ε clockwise z
  rw [normal, dot_sub_left, dot_smul_left, dot_smul_left, sub_eq_zero] at h
  exact h

/-- Evaluation of the differential of u on the velocity, wherever division is valid. -/
theorem du_eq_alpha (z : Plane) (hε : ε ≠ 0) (hD : D L s B C z (u L δ ε z.1 z.2) ≠ 0) :
    dot (gradH L z) (vectorField L s P B C δ ε clockwise z) / ε =
      dot (alpha L s P B C z (u L δ ε z.1 z.2)) (vectorField L s P B C δ ε clockwise z) := by
  rw [alpha_apply, div_eq_div_iff hε hD, mul_comm, field_identity, mul_comm]

/-- Along a solution, the derivative of the scalar coordinate is precisely
the normalized one-form evaluated on the velocity. -/
theorem hasDerivAt_u_of_solution {γ : ℝ → Plane} {t : ℝ}
    (hγ : HasDerivAt γ (vectorField L s P B C δ ε clockwise (γ t)) t)
    (hε : ε ≠ 0) (hD : D L s B C (γ t) (u L δ ε (γ t).1 (γ t).2) ≠ 0) :
    HasDerivAt (fun r => u L δ ε (γ r).1 (γ r).2)
      (dot (alpha L s P B C (γ t) (u L δ ε (γ t).1 (γ t).2))
        (vectorField L s P B C δ ε clockwise (γ t))) t := by
  rw [← du_eq_alpha L s P B C δ ε clockwise (γ t) hε hD]
  exact hasDerivAt_u L δ ε hγ

end Trajectories

/-! ## Restriction to a side -/

variable {i j : Fin k}

theorem W_eq_zero_of_ne {x y : ℝ} (hi : L i x y = 0) (hji : j ≠ i) : W L j x y = 0 := by
  unfold W
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩) hi

theorem W_ne_zero {x y : ℝ} (h : ∀ j, j ≠ i → L j x y ≠ 0) : W L i x y ≠ 0 := by
  unfold W
  exact Finset.prod_ne_zero_iff.mpr fun j hj => h j (Finset.mem_erase.mp hj).1

variable (z : Plane) (r : ℝ)

theorem H_eq_mul_W (i : Fin k) (x y : ℝ) : H L x y = L i x y * W L i x y :=
  (Finset.mul_prod_erase Finset.univ (fun j => L j x y) (Finset.mem_univ i)).symm

theorem gradH_on_side (hi : L i z.1 z.2 = 0) :
    gradH L z = W L i z.1 z.2 • (L i).slope := by
  unfold gradH
  refine Finset.sum_eq_single_of_mem i (Finset.mem_univ _) ?_
  intro j _ hji
  rw [W_eq_zero_of_ne L hi hji, zero_smul]

theorem D_on_side (hi : L i z.1 z.2 = 0) :
    D L s B C z r = W L i z.1 z.2 * C i (s i z.1 z.2) r * B i (s i z.1 z.2) r := by
  unfold D
  refine Finset.sum_eq_single_of_mem i (Finset.mem_univ _) ?_
  intro j _ hji
  simp only [sideTerm, W_eq_zero_of_ne L hi hji, zero_mul]

theorem omega_on_side (hi : L i z.1 z.2 = 0) :
    omega L s P C z r =
      (W L i z.1 z.2 * C i (s i z.1 z.2) r * P i (s i z.1 z.2) r) • (s i).slope := by
  unfold omega
  refine Finset.sum_eq_single_of_mem i (Finset.mem_univ _) ?_
  intro j _ hji
  simp only [sideTerm, W_eq_zero_of_ne L hi hji, zero_mul, zero_smul]

theorem D_ne_zero_on_side (hi : L i z.1 z.2 = 0) (hL : ∀ j, j ≠ i → L j z.1 z.2 ≠ 0)
    (hB : B i (s i z.1 z.2) r ≠ 0) (hC : C i (s i z.1 z.2) r ≠ 0) :
    D L s B C z r ≠ 0 := by
  rw [D_on_side L s B C z r hi]
  exact mul_ne_zero (mul_ne_zero (W_ne_zero L hL) hC) hB

/-- Only the term for this side survives. Nonvanishing of D guarantees that
both the common factor and the original side denominator can be cancelled. -/
theorem alpha_on_side (hi : L i z.1 z.2 = 0) (hD : D L s B C z r ≠ 0) :
    alpha L s P B C z r = (P i (s i z.1 z.2) r / B i (s i z.1 z.2) r) • (s i).slope := by
  rw [D_on_side L s B C z r hi] at hD
  have hw := (mul_ne_zero_iff.mp hD).1
  rw [alpha, D_on_side L s B C z r hi, omega_on_side L s P C z r hi, smul_smul,
    ← div_eq_inv_mul, mul_div_mul_left _ _ hw]

/-- On a side the one-form acts on every displacement as (Pᵢ / Bᵢ) dsᵢ. -/
theorem alpha_on_side_apply (hi : L i z.1 z.2 = 0) (hD : D L s B C z r ≠ 0) (v : Plane) :
    dot (alpha L s P B C z r) v =
      P i (s i z.1 z.2) r / B i (s i z.1 z.2) r * dot (s i).slope v := by
  rw [alpha_on_side L s P B C z r hi hD, dot_smul_left]

/-- With the side coordinate as time, the one-form recovers the given rational equation. -/
theorem alpha_on_parametrized_side {γ : ℝ → Plane} {t : ℝ} {v : Plane}
    (hγ : HasDerivAt γ v t) (hi : L i (γ t).1 (γ t).2 = 0)
    (hs : HasDerivAt (fun a => s i (γ a).1 (γ a).2) 1 t)
    (hD : D L s B C (γ t) r ≠ 0) :
    dot (alpha L s P B C (γ t) r) v =
      P i (s i (γ t).1 (γ t).2) r / B i (s i (γ t).1 (γ t).2) r := by
  rw [alpha_on_side_apply L s P B C (γ t) r hi hD, ((s i).hasDerivAt hγ).unique hs, mul_one]

theorem alpha_general_on_side (hi : L i z.1 z.2 = 0) (hL : ∀ j, j ≠ i → L j z.1 z.2 ≠ 0)
    (hB : B i (s i z.1 z.2) r ≠ 0) :
    alpha L s P B B z r = (P i (s i z.1 z.2) r / B i (s i z.1 z.2) r) • (s i).slope :=
  alpha_on_side L s P B B z r hi (D_ne_zero_on_side L s B B z r hi hL hB hB)

theorem alpha_positive_on_side (hi : L i z.1 z.2 = 0) (hL : ∀ j, j ≠ i → L j z.1 z.2 ≠ 0)
    (hB : B i (s i z.1 z.2) r ≠ 0) :
    alpha L s P B 1 z r = (P i (s i z.1 z.2) r / B i (s i z.1 z.2) r) • (s i).slope :=
  alpha_on_side L s P B 1 z r hi (D_ne_zero_on_side L s B 1 z r hi hL hB one_ne_zero)

end Periodic.Polygon
