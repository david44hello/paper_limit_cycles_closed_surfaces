-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
public import Periodic.Polygon
@[expose] public section
noncomputable section

/-!
# Oriented polygon sides and their affine coordinates

The vertices are consecutive points of a parabola, translated so that a
fixed interior point becomes the origin. The determinant of two consecutive
vertices normalizes both the inward equation and the coordinate along the
side. The segment formulas below apply to any frame.
-/

namespace Periodic.PolygonData

open Periodic.Polygon Set

variable {k : ℕ}

/-- Signed area of the parallelogram spanned by two planar vectors. -/
def det (u v : Plane) : ℝ := u.1 * v.2 - u.2 * v.1

/-- The vertex following `i`, with the final side returning to vertex zero. -/
def nextIndex (i : Fin k) : Fin k :=
  ⟨(i.val + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

theorem nextIndex_val (i : Fin k) : (nextIndex i).val = (i.val + 1) % k := rfl

theorem nextIndex_cases (i : Fin k) :
    (nextIndex i).val = i.val + 1 ∨ (i.val + 1 = k ∧ (nextIndex i).val = 0) := by
  rw [nextIndex_val]
  by_cases h : i.val + 1 < k
  · exact Or.inl (Nat.mod_eq_of_lt h)
  · have he : i.val + 1 = k := by omega
    exact Or.inr ⟨he, by rw [he, Nat.mod_self]⟩

theorem nextIndex_injective : Function.Injective (nextIndex (k := k)) := by
  intro i j hij
  have he := congrArg Fin.val hij
  apply Fin.ext
  rcases nextIndex_cases i with hi | hi <;>
    rcases nextIndex_cases j with hj | hj <;> omega

theorem nextIndex_surjective : Function.Surjective (nextIndex (k := k)) :=
  Finite.surjective_of_injective nextIndex_injective

/-- Each side runs from `a i` to `b i` with the origin strictly to its left.
The affine equations are normalized at the origin. -/
structure Frame (k : ℕ) where
  L : Fin k → Affine
  s : Fin k → Affine
  a : Fin k → Plane
  b : Fin k → Plane
  offset (i : Fin k) : (L i).offset = 1
  L_a (i : Fin k) : L i (a i).1 (a i).2 = 0
  L_b (i : Fin k) : L i (b i).1 (b i).2 = 0
  s_a (i : Fin k) : s i (a i).1 (a i).2 = 0
  s_b (i : Fin k) : s i (b i).1 (b i).2 = 1
  b_eq_a (i j : Fin k) : j.val = (i.val + 1) % k → b i = a j
  L_pos (i j : Fin k) : j ≠ i → j.val ≠ (i.val + 1) % k → 0 < L i (a j).1 (a j).2
  det_pos (i : Fin k) : 0 < det (a i) (b i)

/-- The left half-plane of an oriented side has positive equation when
`det a b > 0`. The constant term is one. -/
def sideEquation (a b : Plane) : Affine :=
  ⟨((a.2 - b.2) / det a b, (b.1 - a.1) / det a b), 1⟩

/-- A linear coordinate obtained by taking signed area with the first vertex. -/
def sideCoordinate (a b : Plane) : Affine :=
  ⟨(-a.2 / det a b, a.1 / det a b), 0⟩

theorem sideEquation_eval (a b z : Plane) (h : 0 < det a b) :
    sideEquation a b z.1 z.2 = det (b - a) (z - a) / det a b := by
  simp only [sideEquation, Affine.eval, dot]
  field_simp
  simp only [det, Prod.fst_sub, Prod.snd_sub]
  ring

theorem sideCoordinate_eval (a b z : Plane) :
    sideCoordinate a b z.1 z.2 = det a z / det a b := by
  simp only [sideCoordinate, Affine.eval, dot, det, div_eq_mul_inv]
  ring

/-- Turn a cyclic list of vertices into a frame using the two signed areas. -/
def Frame.ofVertices (v : Fin k → Plane)
    (hd : ∀ i, 0 < det (v i) (v (nextIndex i)))
    (ht : ∀ i j, j ≠ i → j ≠ nextIndex i →
      0 < det (v (nextIndex i) - v i) (v j - v i)) : Frame k where
  L i := sideEquation (v i) (v (nextIndex i))
  s i := sideCoordinate (v i) (v (nextIndex i))
  a := v
  b i := v (nextIndex i)
  offset _ := rfl
  L_a i := by rw [sideEquation_eval _ _ _ (hd i), sub_self]; simp [det]
  L_b i := by rw [sideEquation_eval _ _ _ (hd i)]; simp [det, mul_comm]
  s_a i := by rw [sideCoordinate_eval]; simp [det, mul_comm]
  s_b i := by rw [sideCoordinate_eval, div_self (hd i).ne']
  b_eq_a i j hj := congrArg v (Fin.ext hj.symm)
  L_pos i j hji hj := by
    rw [sideEquation_eval _ _ _ (hd i)]
    exact div_pos (ht i j hji (fun h => hj (congrArg Fin.val h))) (hd i)
  det_pos := hd

/-- Translate by `(1, 3/2)`, the average of the first three vertices with
weights `1/4, 1/2, 1/4`. This point lies inside even the first triangle. -/
def parabola (x : ℝ) : Plane := (x - 1, x ^ 2 - 3 / 2)

private theorem det_parabola (x y : ℝ) :
    det (parabola x) (parabola y) = (y - x) * ((x - 1) * (y - 1) + 1 / 2) := by
  simp only [det, parabola]
  ring

private theorem det_parabola_sub (x y z : ℝ) :
    det (parabola y - parabola x) (parabola z - parabola x) =
      (y - x) * (z - x) * (z - y) := by
  simp only [det, parabola, Prod.fst_sub, Prod.snd_sub]
  ring

/-- The center lies to the left of every short chord and of the closing chord. -/
theorem parabola_det_pos (hk : 3 ≤ k) (i : Fin k) :
    0 < det (parabola i.val) (parabola (nextIndex i).val) := by
  rw [det_parabola]
  rcases nextIndex_cases i with h | ⟨hlast, h⟩
  · rw [h, Nat.cast_add, Nat.cast_one]
    nlinarith [sq_nonneg ((i.val : ℝ) - 1 / 2)]
  · rw [h, Nat.cast_zero]
    have hi : (2 : ℝ) ≤ i.val := by exact_mod_cast (show 2 ≤ i.val by omega)
    apply mul_pos_of_neg_of_neg <;> linarith

/-- The three chord factors have positive product in each cyclic ordering. -/
theorem parabola_turn_pos (i j : Fin k) (hji : j ≠ i) (hj : j ≠ nextIndex i) :
    0 < det (parabola (nextIndex i).val - parabola i.val)
      (parabola j.val - parabola i.val) := by
  rw [det_parabola_sub]
  have h₁ : j.val ≠ i.val := fun e => hji (Fin.ext e)
  have h₂ : j.val ≠ (nextIndex i).val := fun e => hj (Fin.ext e)
  rcases nextIndex_cases i with h | ⟨hlast, h⟩
  · have hxy : (i.val : ℝ) < (nextIndex i).val := by
      exact_mod_cast (show i.val < (nextIndex i).val by omega)
    rcases lt_or_gt_of_ne h₁ with hlt | hgt
    · have hzx : (j.val : ℝ) < i.val := by exact_mod_cast hlt
      exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (sub_pos.mpr hxy) (sub_neg.mpr hzx))
        (sub_neg.mpr (hzx.trans hxy))
    · have hyz : ((nextIndex i).val : ℝ) < j.val := by
        exact_mod_cast (show (nextIndex i).val < j.val by omega)
      exact mul_pos (mul_pos (sub_pos.mpr hxy) (sub_pos.mpr (hxy.trans hyz))) (sub_pos.mpr hyz)
  · have hyz : ((nextIndex i).val : ℝ) < j.val := by
      exact_mod_cast (show (nextIndex i).val < j.val by omega)
    have hzx : (j.val : ℝ) < i.val := by exact_mod_cast (show j.val < i.val by omega)
    exact mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr (hyz.trans hzx)) (sub_neg.mpr hzx))
      (sub_pos.mpr hyz)

/-- The consecutive parabola chords, followed by the chord back to zero. -/
def parabolaFrame (hk : 3 ≤ k) : Frame k :=
  Frame.ofVertices (fun i => parabola i.val) (parabola_det_pos hk) parabola_turn_pos

theorem frame_nonempty (hk : 3 ≤ k) : Nonempty (Frame k) := ⟨parabolaFrame hk⟩

namespace Frame

variable (F : Frame k) (i j : Fin k)

@[simp] theorem L_origin : F.L i 0 0 = 1 := by
  simp [Affine.eval, dot, F.offset]

theorem b_next : F.b i = F.a (nextIndex i) :=
  F.b_eq_a i (nextIndex i) (nextIndex_val i)

include F in
/-- Two successive sides cannot traverse the same segment in reverse. -/
theorem next_next_ne : nextIndex (nextIndex i) ≠ i := by
  intro h
  have hi := F.det_pos i
  have hj := F.det_pos (nextIndex i)
  rw [F.b_next] at hi
  rw [F.b_next, h] at hj
  unfold det at hi hj
  linarith

include F in
theorem next_ne : nextIndex i ≠ i := by
  intro h
  exact F.next_next_ne i (by rw [h, h])

/-- The affine parametrization, extended to the supporting line. -/
def p (t : ℝ) : Plane := (1 - t) • F.a i + t • F.b i

@[simp] theorem p_zero : F.p i 0 = F.a i := by simp [p]

@[simp] theorem p_one : F.p i 1 = F.b i := by simp [p]

theorem p_one_eq_p_zero : F.p i 1 = F.p (nextIndex i) 0 := by
  rw [F.p_one, F.p_zero, F.b_next]

theorem hasDerivAt_p (t : ℝ) : HasDerivAt (F.p i) (F.b i - F.a i) t := by
  have h := (((hasDerivAt_id' t).const_sub 1).smul_const (F.a i)).add
    ((hasDerivAt_id' t).smul_const (F.b i))
  simp only [neg_smul, one_smul, neg_add_eq_sub] at h
  exact h

theorem affine_p (f : Affine) (t : ℝ) :
    f (F.p i t).1 (F.p i t).2 =
      (1 - t) * f (F.a i).1 (F.a i).2 + t * f (F.b i).1 (F.b i).2 := by
  simp only [Affine.eval, dot, p, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  ring

@[simp] theorem L_p (t : ℝ) : F.L i (F.p i t).1 (F.p i t).2 = 0 := by
  rw [F.affine_p, F.L_a, F.L_b]
  ring

@[simp] theorem s_p (t : ℝ) : F.s i (F.p i t).1 (F.p i t).2 = t := by
  rw [F.affine_p, F.s_a, F.s_b]
  ring

theorem strictMono_s_p : StrictMono (fun t => F.s i (F.p i t).1 (F.p i t).2) := by
  intro t u h
  simpa only [F.s_p] using h

theorem p_injective : Function.Injective (F.p i) := by
  intro t u h
  simpa only [F.s_p] using congrArg (fun z : Plane => F.s i z.1 z.2) h

/-- The differential of the side coordinate evaluates to one on its velocity. -/
theorem dot_s_sub : dot (F.s i).slope (F.b i - F.a i) = 1 := by
  have ha := F.s_a i
  have hb := F.s_b i
  simp only [Affine.eval, dot] at ha hb
  simp only [dot, Prod.fst_sub, Prod.snd_sub]
  linarith

theorem det_p (t : ℝ) : det (F.p i t) (F.b i - F.a i) = det (F.a i) (F.b i) := by
  simp only [det, p, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, Prod.fst_sub, Prod.snd_sub]
  ring

theorem det_p_pos (t : ℝ) : 0 < det (F.p i t) (F.b i - F.a i) := by
  rw [F.det_p]
  exact F.det_pos i

theorem p_ne_zero (t : ℝ) : F.p i t ≠ 0 := by
  intro h
  have hd := F.det_p_pos i t
  simp [h, det] at hd

theorem L_a_eq_zero_iff : F.L j (F.a i).1 (F.a i).2 = 0 ↔ j = i ∨ nextIndex j = i := by
  constructor
  · intro hz
    by_contra! hn
    exact (F.L_pos j i (Ne.symm hn.1) (fun he => hn.2 (Fin.ext he.symm))).ne' hz
  · rintro (rfl | rfl)
    · exact F.L_a _
    · rw [← F.b_next, F.L_b]

theorem L_b_eq_zero_iff : F.L j (F.b i).1 (F.b i).2 = 0 ↔ j = i ∨ j = nextIndex i := by
  rw [F.b_next, F.L_a_eq_zero_iff, nextIndex_injective.eq_iff, or_comm]

/-- The initial endpoints give exactly one vertex per side. -/
theorem a_injective : Function.Injective F.a := by
  intro i j he
  have hz : F.L i (F.a j).1 (F.a j).2 = 0 := by rw [← he, F.L_a]
  rcases (F.L_a_eq_zero_iff j i).mp hz with h | h
  · exact h
  · have hs := F.s_b i
    rw [F.b_next, h, ← he, F.s_a] at hs
    exact (zero_ne_one hs).elim

theorem L_a_nonneg : 0 ≤ F.L j (F.a i).1 (F.a i).2 := by
  by_cases hz : j = i ∨ nextIndex j = i
  · exact le_of_eq ((F.L_a_eq_zero_iff i j).mpr hz).symm
  · push Not at hz
    exact (F.L_pos j i (Ne.symm hz.1) (fun he => hz.2 (Fin.ext he.symm))).le

theorem L_b_nonneg : 0 ≤ F.L j (F.b i).1 (F.b i).2 := by
  rw [F.b_next]
  exact F.L_a_nonneg _ _

theorem L_p_zero_iff : F.L j (F.p i 0).1 (F.p i 0).2 = 0 ↔ j = i ∨ nextIndex j = i := by
  rw [F.p_zero, F.L_a_eq_zero_iff]

theorem L_p_one_iff : F.L j (F.p i 1).1 (F.p i 1).2 = 0 ↔ j = i ∨ j = nextIndex i := by
  rw [F.p_one, F.L_b_eq_zero_iff]

variable {t : ℝ}

theorem L_p_nonneg (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ F.L j (F.p i t).1 (F.p i t).2 := by
  rw [F.affine_p]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (F.L_a_nonneg i j))
    (mul_nonneg ht.1 (F.L_b_nonneg i j))

/-- On the open side every other equation is strictly positive. At least one
endpoint has a positive value, since two sides cannot share both endpoints. -/
theorem L_p_pos (ht : t ∈ Ioo (0 : ℝ) 1) (hji : j ≠ i) :
    0 < F.L j (F.p i t).1 (F.p i t).2 := by
  rw [F.affine_p]
  by_cases h : nextIndex j = i
  · have hj : j ≠ nextIndex i := by
      intro he
      exact F.next_next_ne i (he ▸ h)
    have hb : 0 < F.L j (F.b i).1 (F.b i).2 :=
      (F.L_b_nonneg i j).lt_of_ne (fun he =>
        ((F.L_b_eq_zero_iff i j).mp he.symm).elim hji hj)
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2.le) (F.L_a_nonneg i j))
      (mul_pos ht.1 hb)
  · have ha := F.L_pos j i (Ne.symm hji) (fun he => h (Fin.ext he.symm))
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht.2) ha)
      (mul_nonneg ht.1.le (F.L_b_nonneg i j))

theorem L_p_eq_zero_iff_of_mem_Ioo (ht : t ∈ Ioo (0 : ℝ) 1) :
    F.L j (F.p i t).1 (F.p i t).2 = 0 ↔ j = i := by
  constructor
  · intro h
    by_contra hji
    exact (F.L_p_pos i j ht hji).ne' h
  · rintro rfl
    exact F.L_p _ _

/-- Exactly the incident equations vanish, including at the closing vertex. -/
theorem L_p_eq_zero_iff (ht : t ∈ Icc (0 : ℝ) 1) :
    F.L j (F.p i t).1 (F.p i t).2 = 0 ↔
      j = i ∨ (t = 0 ∧ nextIndex j = i) ∨ (t = 1 ∧ j = nextIndex i) := by
  rcases ht.1.eq_or_lt with he | h₀
  · subst t
    simp [F.L_a_eq_zero_iff]
  rcases ht.2.eq_or_lt with he | h₁
  · subst t
    simp [F.L_b_eq_zero_iff]
  simp [F.L_p_eq_zero_iff_of_mem_Ioo i j ⟨h₀, h₁⟩, h₀.ne', h₁.ne]

theorem H_p (t : ℝ) : H F.L (F.p i t).1 (F.p i t).2 = 0 := by
  rw [H_eq_mul_W F.L i, F.L_p, zero_mul]

theorem W_p_eq_zero_of_ne (t : ℝ) (hji : j ≠ i) :
    W F.L j (F.p i t).1 (F.p i t).2 = 0 :=
  W_eq_zero_of_ne F.L (F.L_p i t) hji

theorem W_p_pos (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < W F.L i (F.p i t).1 (F.p i t).2 :=
  Finset.prod_pos fun j hj => F.L_p_pos i j ht (Finset.mem_erase.mp hj).1

/-- At a vertex even the product omitting one incident equation vanishes. -/
theorem W_p_one : W F.L j (F.p i 1).1 (F.p i 1).2 = 0 := by
  by_cases h : j = i
  · subst j
    rw [F.p_one_eq_p_zero]
    exact F.W_p_eq_zero_of_ne _ _ _ (F.next_ne i).symm
  exact F.W_p_eq_zero_of_ne _ _ _ h

theorem W_p_zero : W F.L j (F.p i 0).1 (F.p i 0).2 = 0 := by
  obtain ⟨m, rfl⟩ := nextIndex_surjective i
  rw [← F.p_one_eq_p_zero, F.W_p_one]

end Frame

end Periodic.PolygonData
