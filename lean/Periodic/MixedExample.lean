-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
@[expose] public section
noncomputable section

/-!
# Polynomial and trigonometric pieces of a polygon equation

The first variable is the parameter on a side and has weight one.
The dependent variable has weight `k`, the number of sides.
-/

open Real Set Filter Topology
namespace Periodic.MixedExample

variable {k n d : ℕ} {f : Scalar}

/-- Affine rescaling, allowing a signed or zero slope. -/
def affine (z₀ w s : ℝ) : ℝ := z₀ + w * s

/-- Time as a function of the rescaled tangent of the half-angle. -/
def phase (mid z₀ w s : ℝ) : ℝ := mid + 2 * arctan (affine z₀ w s)

/-- One extra denominator factor accounts for the time derivative. -/
def denom (d : ℕ) (z₀ w : ℝ) : Scalar := fun s _ => (1 + affine z₀ w s ^ 2) ^ (d + 1)

private theorem deg_scale (c : ℝ) {p : Scalar} (hp : Deg k d p) :
    Deg k d (fun s x => c * p s x) := by
  simpa only [zero_add] using (Deg.const c).mul hp

private theorem deg_pow {p : Scalar} (hp : Deg k d p) (m : ℕ) :
    Deg k (d * m) (fun s x => p s x ^ m) := by
  induction m with
  | zero => simpa only [mul_zero, pow_zero] using (Deg.const (k := k) 1)
  | succ m ih => simpa only [Nat.mul_succ, pow_succ] using ih.mul hp

private theorem deg_sum {ι : Type*} (t : Finset ι) (p : ι → Scalar)
    (hp : ∀ i ∈ t, Deg k d (p i)) :
    Deg k d (fun s x => ∑ i ∈ t, p i s x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Deg.const (k := k) 0).mono (Nat.zero_le d)
  | @insert i t hi ih =>
    rw [Finset.forall_mem_insert] at hp
    simpa only [Finset.sum_insert hi] using hp.1.add (ih hp.2)

private theorem deg_affine (k : ℕ) (z₀ w : ℝ) :
    Deg k 1 (fun s _ => affine z₀ w s) :=
  ((Deg.const z₀).mono (Nat.zero_le 1)).add (deg_scale w Deg.fst)

private theorem deg_quadratic (k : ℕ) (z₀ w : ℝ) :
    Deg k 2 (fun s _ => 1 + affine z₀ w s ^ 2) :=
  ((Deg.const 1).mono (Nat.zero_le 2)).add (deg_pow (deg_affine k z₀ w) 2)

theorem deg_denom (k d : ℕ) (z₀ w : ℝ) : Deg k (2 * d + 2) (denom d z₀ w) := by
  unfold denom
  simpa only [Nat.mul_succ] using deg_pow (deg_quadratic k z₀ w) (d + 1)

theorem denom_pos (d : ℕ) (z₀ w s x : ℝ) : 0 < denom d z₀ w s x := by
  unfold denom
  positivity

/-- Homogenize the two arguments with a common quadratic denominator.
Raising a degree bound multiplies the old numerator by the missing power
of that denominator. This polynomial identity needs no division. -/
theorem deg_homogenize {p : Scalar} (hp : Deg 1 d p) {D c r : ℝ → ℝ}
    (hD : Deg k 2 (fun s _ => D s)) (hc : Deg k 2 (fun s _ => D s * c s))
    (hr : Deg k 2 (fun s _ => D s * r s)) :
    Deg k (2 * d) (fun s _ => D s ^ d * p (c s) (r s)) := by
  induction hp with
  | const a => simpa only [mul_zero, pow_zero, one_mul] using Deg.const (k := k) a
  | fst => simpa only [mul_one, pow_one] using hc
  | snd => simpa only [mul_one, pow_one] using hr
  | add _ _ ih ig =>
    simp only [mul_add]
    exact ih.add ig
  | mul _ _ ih ig =>
    rw [Nat.mul_add]
    convert ih.mul ig using 1
    funext s x
    rw [pow_add]
    ring
  | mono _ h ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.mul_add]
    convert ih.mul (deg_pow hD m) using 1
    funext s x
    rw [pow_add]
    ring

private theorem cos_half_angle (z : ℝ) :
    (1 + z ^ 2) * cos (2 * arctan z) = 1 + (-1) * z ^ 2 := by
  rw [cos_two_mul, cos_arctan, div_pow, Real.sq_sqrt (by positivity)]
  field_simp
  ring

private theorem sin_half_angle (z : ℝ) :
    (1 + z ^ 2) * sin (2 * arctan z) = 2 * z := by
  rw [sin_two_mul, sin_arctan, cos_arctan, ← mul_div_assoc (2 : ℝ) z, div_mul_div_comm,
    ← sq, Real.sq_sqrt (by positivity)]
  field_simp

/-- Clearing the denominator of a trigonometric coefficient costs twice its degree. -/
theorem deg_trig_coeff (k : ℕ) {g : ℝ → ℝ} (hg : Trig d g) (mid z₀ w : ℝ) :
    Deg k (2 * d) (fun s _ => (1 + affine z₀ w s ^ 2) ^ d * g (phase mid z₀ w s)) := by
  obtain ⟨p, hp, he⟩ := hg
  have hc : Deg k 2 (fun s _ =>
      (1 + affine z₀ w s ^ 2) * cos (2 * arctan (affine z₀ w s))) := by
    simp only [cos_half_angle]
    exact ((Deg.const 1).mono (Nat.zero_le 2)).add (deg_scale (-1) (deg_pow (deg_affine k z₀ w) 2))
  have hs : Deg k 2 (fun s _ =>
      (1 + affine z₀ w s ^ 2) * sin (2 * arctan (affine z₀ w s))) := by
    simp only [sin_half_angle]
    exact (deg_scale 2 (deg_affine k z₀ w)).mono (by decide)
  simp only [he]
  apply deg_homogenize hp (deg_quadratic k z₀ w)
  · convert (deg_scale (cos mid) hc).add (deg_scale (-sin mid) hs) using 1
    funext s x
    rw [phase, cos_add]
    ring
  · convert (deg_scale (sin mid) hc).add (deg_scale (cos mid) hs) using 1
    funext s x
    rw [phase, sin_add]
    ring

/-- Affine substitution preserves the time degree of a polynomial coefficient. -/
theorem deg_poly_coeff (k : ℕ) {g : ℝ → ℝ} (hg : Poly d g) (a w : ℝ) :
    Deg k d (fun s _ => g (affine a w s)) := by
  obtain ⟨p, hp, he⟩ := hg
  simp only [he, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  apply deg_sum (Finset.range (d + 1)) (fun i s _ => p.coeff i * affine a w s ^ i)
  intro i hi
  apply (deg_scale (p.coeff i) (deg_pow (deg_affine k a w) i)).mono
  rw [one_mul]
  exact Nat.le_of_lt_succ (Finset.mem_range.mp hi)

/-- A common coefficient multiplier can be taken outside the sum.
The powers of the dependent variable contribute at most `k * n`. -/
theorem deg_scalarEq {a : Fin (n + 1) → ℝ → ℝ} {t c : ℝ → ℝ}
    (ha : ∀ j, Deg k d (fun s _ => c s * a j (t s))) :
    Deg k (d + k * n) (fun s x => c s * scalarEq n a (t s) x) := by
  simp only [scalarEq, Finset.mul_sum, ← mul_assoc]
  apply deg_sum Finset.univ (fun j s x => c s * a j (t s) * x ^ j.val)
  intro j _
  exact ((ha j).mul (deg_pow Deg.snd j.val)).mono
    (Nat.add_le_add_left (Nat.mul_le_mul_left k (Nat.le_of_lt_succ j.isLt)) d)

theorem hasStrictDerivAt_affine (a w s : ℝ) : HasStrictDerivAt (affine a w) w s := by
  unfold affine
  simpa only [mul_one, id_eq] using ((hasStrictDerivAt_id s).const_mul w).const_add a

theorem hasStrictDerivAt_phase (mid z₀ w s : ℝ) :
    HasStrictDerivAt (phase mid z₀ w) (2 * w / (1 + affine z₀ w s ^ 2)) s := by
  have h := ((hasStrictDerivAt_affine z₀ w s).arctan.const_mul 2).const_add mid
  unfold phase
  convert h using 1
  ring

/-- For arbitrary phase origin and affine half-angle coordinate, the denominator
is positive everywhere. Clearing the denominator of the derivative contributes
the constant factor `2 * w` to the numerator. -/
theorem trig_piece (k : ℕ) (hf : TrigEquation n d f) (mid z₀ w : ℝ) :
    ∃ P : Scalar, Deg k (2 * d + k * n) P ∧ Deg k (2 * d + 2) (denom d z₀ w) ∧
      (∀ s x, 0 < denom d z₀ w s x) ∧
      ∀ s x, P s x / denom d z₀ w s x =
        deriv (phase mid z₀ w) s * f (phase mid z₀ w s) x := by
  obtain ⟨a, ha, rfl⟩ := hf
  have hp := deg_scalarEq (a := a) (t := phase mid z₀ w)
    (c := fun s => (1 + affine z₀ w s ^ 2) ^ d)
    (fun j => deg_trig_coeff k (ha j) mid z₀ w)
  refine ⟨_, deg_scale (2 * w) hp, deg_denom k d z₀ w, denom_pos d z₀ w, ?_⟩
  intro s x
  rw [(hasStrictDerivAt_phase mid z₀ w s).hasDerivAt.deriv, denom, pow_succ]
  have h : 0 < 1 + affine z₀ w s ^ 2 := by positivity
  field_simp
  ring

/-- Polynomial time coefficients allow the sharper bound `d + k * n`
and the constant denominator one, for every affine rescaling. -/
theorem poly_piece (k : ℕ) (hf : ∃ a, (∀ j, Poly d (a j)) ∧ f = scalarEq n a)
    (t₀ w : ℝ) :
    let B : Scalar := fun _ _ => 1
    ∃ P : Scalar, Deg k (d + k * n) P ∧ Deg k 0 B ∧ (∀ s x, 0 < B s x) ∧
      ∀ s x, P s x / B s x = deriv (affine t₀ w) s * f (affine t₀ w s) x := by
  dsimp only
  obtain ⟨a, ha, rfl⟩ := hf
  have hp : Deg k (d + k * n) (fun s x => scalarEq n a (affine t₀ w s) x) := by
    simpa only [one_mul] using
      deg_scalarEq (k := k) (d := d) (a := a) (t := affine t₀ w) (c := fun _ => 1)
        (fun j => by simpa only [one_mul] using deg_poly_coeff k (ha j) t₀ w)
  refine ⟨_, deg_scale w hp, Deg.const 1, fun _ _ => zero_lt_one, ?_⟩
  intro s x
  rw [div_one, (hasStrictDerivAt_affine t₀ w s).hasDerivAt.deriv]

variable {a b : ℝ} {t : ℝ → ℝ}

/-- A time change between the two closed intervals. Strict differentiability
also gives the inverse chain rule at both ends of a nontrivial interval. -/
structure Rescaling (t : ℝ → ℝ) (a b : ℝ) : Prop where
  zero : t 0 = a
  one : t 1 = b
  mono : Monotone t
  diff : ∀ s, HasStrictDerivAt t (deriv t s) s
  pos : a < b → ∀ s, 0 < deriv t s

theorem Rescaling.image (ht : Rescaling t a b) : t '' Icc 0 1 = Icc a b := by
  have hc : Continuous t := continuous_iff_continuousAt.mpr
    fun s => (ht.diff s).hasDerivAt.continuousAt
  rw [hc.continuousOn.image_Icc_of_monotoneOn zero_le_one (ht.mono.monotoneOn _),
    ht.zero, ht.one]

theorem affine_rescaling (hab : a ≤ b) : Rescaling (affine a (b - a)) a b := by
  have hd := hasStrictDerivAt_affine a (b - a)
  refine ⟨by simp [affine], by simp [affine], ?_, ?_, ?_⟩
  · exact fun _ _ h => add_le_add_right (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hab)) _
  · intro s
    rw [(hd s).hasDerivAt.deriv]
    exact hd s
  · intro h s
    rw [(hd s).hasDerivAt.deriv]
    exact sub_pos.mpr h

/-- At the two endpoints the half-angles relative to the midpoint are
opposites, with absolute value a quarter of the interval length. -/
def phaseOn (a b : ℝ) : ℝ → ℝ :=
  let r := tan ((b - a) / 4)
  phase ((a + b) / 2) (-r) (2 * r)

theorem phase_rescaling (hab : a ≤ b) (hlen : b - a < 2 * π) :
    Rescaling (phaseOn a b) a b := by
  let r := tan ((b - a) / 4)
  have hq : (b - a) / 4 < π / 2 := by linarith
  have hr : 0 ≤ r := tan_nonneg_of_nonneg_of_le_pi_div_two (by linarith) hq.le
  have hinv : arctan r = (b - a) / 4 := arctan_tan (by linarith [pi_pos]) hq
  have hd := hasStrictDerivAt_phase ((a + b) / 2) (-r) (2 * r)
  change Rescaling (phase ((a + b) / 2) (-r) (2 * r)) a b
  constructor
  · rw [phase, affine, mul_zero, add_zero, arctan_neg, hinv]
    ring
  · rw [phase, affine, mul_one, show -r + 2 * r = r by ring, hinv]
    ring
  · intro s u h
    unfold phase affine
    gcongr
  · intro s
    rw [(hd s).hasDerivAt.deriv]
    exact hd s
  · intro h s
    have hr' : 0 < r := tan_pos_of_pos_of_lt_pi_div_two (by linarith) hq
    rw [(hd s).hasDerivAt.deriv]
    positivity

/-- Pull an actual solution back along a differentiable change of time. -/
theorem solves_comp {g : Scalar} {u : ℝ → ℝ}
    (hu : Solves f a b u) (ht : MapsTo t (Icc 0 1) (Icc a b))
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ t s)
    (hg : ∀ s x, g s x = deriv t s * f (t s) x) :
    Solves g 0 1 (u ∘ t) := by
  intro s hs
  rw [hg, mul_comm]
  exact (hu _ (ht hs)).comp s (hd s hs).hasDerivAt

variable {g : Scalar}

theorem Rescaling.solves (ht : Rescaling t a b)
    (hg : ∀ s x, g s x = deriv t s * f (t s) x) {u : ℝ → ℝ} (hu : Solves f a b u) :
    Solves g 0 1 (u ∘ t) :=
  solves_comp hu (fun _ hs => ht.image ▸ mem_image_of_mem t hs)
    (fun s _ => (ht.diff s).hasDerivAt.differentiableAt) hg

/-- For a nontrivial interval the inverse time change transports solutions back.
Values of the inverse off the range of `t` play no role. -/
theorem Rescaling.solves_inv (ht : Rescaling t a b) (hab : a < b)
    (hg : ∀ s x, g s x = deriv t s * f (t s) x) {v : ℝ → ℝ} (hv : Solves g 0 1 v) :
    Solves f a b (v ∘ Function.invFun t) := by
  have hi := Function.leftInverse_invFun (strictMono_of_deriv_pos (ht.pos hab)).injective
  intro r hr
  rw [← ht.image] at hr
  obtain ⟨s, hs, rfl⟩ := hr
  have hn := (ht.pos hab s).ne'
  have hd : HasDerivAt (Function.invFun t) (deriv t s)⁻¹ (t s) :=
    ((ht.diff s).to_local_left_inverse hn (Eventually.of_forall hi)).hasDerivAt
  have h : HasDerivAt v (deriv t s * f (t s) (v s)) (Function.invFun t (t s)) := by
    rw [hi s, ← hg]
    exact hv s hs
  rw [Function.comp_apply, hi s]
  convert h.comp (t s) hd using 1
  field_simp

/-- The endpoint relation is preserved even for a singleton time interval.
In that case the rescaled trajectory is constant by the mean value theorem. -/
theorem Rescaling.ends_iff (ht : Rescaling t a b)
    (hg : ∀ s x, g s x = deriv t s * f (t s) x) (x y : ℝ) :
    Ends g 1 x y ↔ ∃ u, Solves f a b u ∧ u a = x ∧ u b = y := by
  constructor
  · rintro ⟨v, hv, hx, hy⟩
    have hab : a ≤ b := by simpa only [ht.zero, ht.one] using ht.mono (zero_le_one : (0 : ℝ) ≤ 1)
    rcases hab.eq_or_lt with rfl | h
    · obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope v (fun s => g s (v s)) zero_lt_one
        (fun s hs => (hv s hs).continuousAt.continuousWithinAt)
        (fun s hs => hv s (Ioo_subset_Icc_self hs))
      have hconst : t =ᶠ[𝓝 c] fun _ => a := by
        filter_upwards [Ioo_mem_nhds hc.1 hc.2] with s hs
        have hs' : t s ∈ Icc a a := ht.image ▸ mem_image_of_mem t (Ioo_subset_Icc_self hs)
        exact le_antisymm hs'.2 hs'.1
      rw [hg, hconst.deriv_eq, deriv_const, zero_mul, sub_zero, div_one, hx, hy] at he
      let u := affine (x - f a x * a) (f a x)
      have hu : u a = x := sub_add_cancel _ _
      refine ⟨u, ?_, hu, hu.trans (sub_eq_zero.mp he.symm).symm⟩
      intro r hr
      rw [show r = a from le_antisymm hr.2 hr.1, hu]
      exact (hasStrictDerivAt_affine _ _ _).hasDerivAt
    · have hi := Function.leftInverse_invFun (strictMono_of_deriv_pos (ht.pos h)).injective
      refine ⟨_, ht.solves_inv h hg hv, ?_, ?_⟩
      · rw [Function.comp_apply, ← ht.zero, hi 0, hx]
      · rw [Function.comp_apply, ← ht.one, hi 1, hy]
  · rintro ⟨u, hu, hx, hy⟩
    exact ⟨_, ht.solves hg hu, by rw [Function.comp_apply, ht.zero, hx],
      by rw [Function.comp_apply, ht.one, hy]⟩

/-- Uniform bounds for either type of piece on an ordered interval. -/
theorem mixed_piece (k : ℕ) (hab : a ≤ b) (hf : Piece n d a b f) :
    ∃ (t : ℝ → ℝ) (P B : Scalar), Rescaling t a b ∧
      Deg k (2 * d + k * n) P ∧ Deg k (2 * d + 2) B ∧ (∀ s x, 0 < B s x) ∧
      ∀ s x, P s x / B s x = deriv t s * f (t s) x := by
  rcases hf with h | ⟨h, hlen⟩
  · obtain ⟨P, hp, hb, hpos, he⟩ := poly_piece k h a (b - a)
    exact ⟨_, P, _, affine_rescaling hab, hp.mono (by omega), hb.mono (Nat.zero_le _), hpos, he⟩
  · let r := tan ((b - a) / 4)
    obtain ⟨P, hp, hb, hpos, he⟩ := trig_piece k h ((a + b) / 2) (-r) (2 * r)
    exact ⟨_, P, _, phase_rescaling hab hlen, hp, hb, hpos, he⟩

/-- After splitting and padding, the same number `k` counts the pieces and
weights the dependent variable. The set of closed initial values is unchanged,
so in particular isolation of any such value is unchanged. -/
theorem mixed_list {A C : Fin k → ℝ} {F : Fin k → Scalar}
    (hab : ∀ i, A i ≤ C i) (hf : ∀ i, Piece n d (A i) (C i) (F i)) :
    ∃ P B : Fin k → Scalar, (∀ i, Deg k (2 * d + k * n) (P i)) ∧
      (∀ i, Deg k (2 * d + 2) (B i)) ∧ (∀ i s x, 0 < B i s x) ∧
      ∀ x, PiecewiseClosed P B x ↔
        ∃ v : ℕ → ℝ, v 0 = x ∧ v k = x ∧
          ∀ i : Fin k, ∃ u, Solves (F i) (A i) (C i) u ∧
            u (A i) = v i.val ∧ u (C i) = v (i.val + 1) := by
  choose t P B ht hp hb hpos he using fun i => mixed_piece k (hab i) (hf i)
  have ends (i : Fin k) := (ht i).ends_iff (g := fun s x => P i s x / B i s x) (he i)
  refine ⟨P, B, hp, hb, hpos, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨v, u, hv, hvk, hu⟩
    refine ⟨v, hv, hvk, fun i => (ends i _ _).mp ?_⟩
    obtain ⟨h₀, h₁, _, hsol⟩ := hu i
    exact ⟨u i, hsol, h₀, h₁⟩
  · rintro ⟨v, hv, hvk, hu⟩
    have h (i : Fin k) := (ends i _ _).mpr (hu i)
    unfold Ends at h
    choose u hsol h₀ h₁ using h
    exact ⟨v, u, hv, hvk, fun i =>
      ⟨h₀ i, h₁ i, fun s _ => (hpos i s (u i s)).ne', hsol i⟩⟩

end Periodic.MixedExample
