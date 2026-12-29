-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
public import Periodic.Profile
@[expose] public section
noncomputable section

open Real Filter Topology

namespace Periodic.NodeLimit

private theorem tendsto_div_scale (a : ℝ) :
    Tendsto (fun N : ℝ => a / N) atTop (𝓝 0) := by
  simpa only [div_eq_mul_inv, mul_zero] using
    (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul a

/-- The sine coordinate has unit slope at the node, including zero displacement. -/
theorem tendsto_mul_sin_div (a : ℝ) :
    Tendsto (fun N : ℝ => N * sin (a / N)) atTop (𝓝 a) := by
  have h := ((continuous_sinc.tendsto 0).comp (tendsto_div_scale a)).const_mul a
  rw [sinc_zero, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
  simp only [Function.comp_apply]
  by_cases ha : a = 0
  · simp [ha]
  rw [sinc_of_ne_zero (div_ne_zero ha hN.ne')]
  field_simp

/-- The half-angle identity gives the quadratic term of the cosine defect. -/
theorem tendsto_sq_mul_one_sub_cos_div (a : ℝ) :
    Tendsto (fun N : ℝ => N ^ 2 * (1 - cos (a / N))) atTop (𝓝 (a ^ 2 / 2)) := by
  have h := ((tendsto_mul_sin_div (a / 2)).pow 2).const_mul 2
  rw [show 2 * (a / 2) ^ 2 = a ^ 2 / 2 by ring] at h
  refine h.congr' (Eventually.of_forall fun N => ?_)
  dsimp only
  rw [show a / N = 2 * (a / 2 / N) by ring, cos_two_mul_eq_one_sub]
  ring

/-- Dividing by the scale to the degree bound retains only the coefficient at that
degree. The limiting argument may vanish, as happens at an antipodal node. -/
theorem tendsto_eval_div_pow {p : Polynomial ℝ} {m : ℕ} (hp : p.natDegree ≤ m)
    {x : ℝ → ℝ} {a : ℝ} (hx : Tendsto (fun N => x N / N) atTop (𝓝 a)) :
    Tendsto (fun N => p.eval (x N) / N ^ m) atTop (𝓝 (p.coeff m * a ^ m)) := by
  have hsum : (∑ k ∈ Finset.range (m + 1), p.coeff k * a ^ k * (0 : ℝ) ^ (m - k)) =
      p.coeff m * a ^ m := by
    rw [Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr (Nat.lt_succ_self m))]
    · simp
    · intro k hk hkm
      have hk' := Finset.mem_range.mp hk
      rw [zero_pow (show m - k ≠ 0 by omega), mul_zero]
  rw [← hsum]
  simp_rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.sum_div]
  refine tendsto_finsetSum _ fun k hk => ?_
  have hkm := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have h := ((hx.pow k).const_mul (p.coeff k)).mul (tendsto_inv_atTop_zero.pow (m - k))
  refine h.congr' (Eventually.of_forall fun N => ?_)
  simp only [div_eq_mul_inv, mul_pow, mul_assoc, ← inv_pow, ← pow_add, Nat.add_sub_of_le hkm]

/-- One quadratic zero in a finite product raised to the power r absorbs any
power of the scale strictly below 2r. -/
private theorem tendsto_pow_mul_prod {ι : Type*} [DecidableEq ι] {u : Finset ι}
    {i : ι} (hi : i ∈ u) {e r : ℕ} (her : e < 2 * r)
    {f : ι → ℝ → ℝ} {b : ι → ℝ} (hf : ∀ j, Tendsto (f j) atTop (𝓝 (b j)))
    {c : ℝ} (h : Tendsto (fun N : ℝ => N ^ 2 * f i N) atTop (𝓝 c)) :
    Tendsto (fun N : ℝ => N ^ e * ∏ j ∈ u, f j N ^ r) atTop (𝓝 0) := by
  have hrest := tendsto_finsetProd (f := fun j N => f j N ^ r) (a := fun j => b j ^ r)
    (u.erase i) (fun j _ => (hf j).pow r)
  have hz := (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow (2 * r - e)
  have hlim := ((h.pow r).mul hz).mul hrest
  rw [zero_pow (show 2 * r - e ≠ 0 by omega), mul_zero, zero_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
  have heq : N ^ (2 * r) * (N⁻¹) ^ (2 * r - e) = N ^ e := by
    calc
      _ = N ^ e * N ^ (2 * r - e) * (N⁻¹) ^ (2 * r - e) := by
        rw [← pow_add, Nat.add_sub_of_le her.le]
      _ = N ^ e := by rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hN.ne', one_pow, mul_one]
  rw [← Finset.mul_prod_erase u _ hi, mul_pow, ← pow_mul, mul_right_comm (N ^ (2 * r)),
    heq, mul_assoc]

variable {L m : ℕ} {τ ε w : Fin L → ℝ} {Q : Fin L → Polynomial ℝ}

theorem tendsto_node (τ : Fin L → ℝ) (i : Fin L) (a : ℝ) :
    Tendsto (fun N : ℝ => τ i + a / N) atTop (𝓝 (τ i)) := by
  simpa only [add_zero] using (tendsto_div_scale a).const_add (τ i)

private theorem tendsto_D (τ : Fin L → ℝ) (i j : Fin L) (a : ℝ) :
    Tendsto (fun N : ℝ => Profile.D τ j (τ i + a / N)) atTop (𝓝 (Profile.D τ j (τ i))) :=
  ((Profile.trig_contDiff (Profile.trig_D τ j)).continuous.tendsto _).comp
    (tendsto_node τ i a)

theorem tendsto_sq_mul_D (τ : Fin L → ℝ) (i : Fin L) (a : ℝ) :
    Tendsto (fun N : ℝ => N ^ 2 * Profile.D τ i (τ i + a / N)) atTop (𝓝 (a ^ 2 / 2)) := by
  simpa only [Profile.D, add_sub_cancel_left] using tendsto_sq_mul_one_sub_cos_div a

/-- The squared product in the baseline has a fourth-order zero at the node. -/
theorem tendsto_baseline_product (τ : Fin L → ℝ) (i : Fin L) (a : ℝ) :
    Tendsto (fun N : ℝ => N ^ 2 * ∏ j, Profile.D τ j (τ i + a / N) ^ 2) atTop (𝓝 0) :=
  tendsto_pow_mul_prod (Finset.mem_univ i) (by decide : 2 < 2 * 2)
    (fun j => tendsto_D τ i j a) (tendsto_sq_mul_D τ i a)

/-- Both terms of the baseline vanish at every fixed displacement on the node scale. -/
theorem tendsto_baseline (τ : Fin L → ℝ) (i : Fin L) (a : ℝ) :
    Tendsto (fun N : ℝ => 1 / N ^ 2 + N ^ 2 * ∏ j, Profile.D τ j (τ i + a / N) ^ 2)
      atTop (𝓝 0) := by
  have hoff : Tendsto (fun N : ℝ => 1 / N ^ 2) atTop (𝓝 0) := by
    simpa only [one_div, inv_pow, zero_pow (by decide : 2 ≠ 0)] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2
  simpa only [zero_add] using hoff.add (tendsto_baseline_product τ i a)

/-- At node i, the weight of any other node j absorbs the full degree bound.
The strict inequality holds even when m is odd. -/
theorem tendsto_pow_mul_weight_other (m : ℕ) (τ : Fin L → ℝ) {i j : Fin L} (hij : i ≠ j)
    (a : ℝ) :
    Tendsto (fun N : ℝ => N ^ m * Profile.weight m τ j (τ i + a / N)) atTop (𝓝 0) := by
  have hi : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  have h : Tendsto (fun N : ℝ => N ^ 2 * (Profile.D τ i (τ i + a / N) / Profile.D τ i (τ j)))
      atTop (𝓝 (a ^ 2 / 2 / Profile.D τ i (τ j))) := by
    simpa only [mul_div_assoc] using (tendsto_sq_mul_D τ i a).div_const (Profile.D τ i (τ j))
  exact tendsto_pow_mul_prod hi (show m < 2 * (m / 2 + 1) by omega)
    (fun k => (tendsto_D τ i k a).div_const (Profile.D τ k (τ j))) h

/-- At any other node the polynomial divided by the scale to the power m has a
finite limit, while the weight multiplied by that same power tends to zero. -/
theorem tendsto_summand_other (τ ε w : Fin L → ℝ) {i j : Fin L} (hij : i ≠ j)
    (hQ : (Q j).natDegree ≤ m) (a : ℝ) :
    Tendsto (fun N : ℝ => Profile.summand m τ ε w Q N j (τ i + a / N)) atTop (𝓝 0) := by
  have harg : Tendsto (fun N : ℝ => (ε j * N * sin (τ i + a / N - τ j) / w j) / N)
      atTop (𝓝 (ε j * sin (τ i - τ j) / w j)) := by
    have hc : Continuous (fun t : ℝ => ε j * sin (t - τ j) / w j) := by fun_prop
    refine ((hc.tendsto (τ i)).comp (tendsto_node τ i a)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
    simp only [Function.comp_apply]
    rw [div_right_comm, mul_right_comm (ε j) N, mul_div_cancel_right₀ _ hN.ne']
  have h := (tendsto_eval_div_pow hQ harg).mul (tendsto_pow_mul_weight_other m τ hij a)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
  rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero m hN.ne')]
  rfl

/-- The signed displacement cancels the direction and width in the sine coordinate. -/
theorem tendsto_summand_self (m : ℕ) (Q : Fin L → Polynomial ℝ)
    (hD : ∀ i j, i ≠ j → 0 < Profile.D τ j (τ i)) (i : Fin L)
    (hε : ε i ^ 2 = 1) (hw : 0 < w i) (s : ℝ) :
    Tendsto (fun N : ℝ => Profile.summand m τ ε w Q N i (τ i + ε i * w i * s / N))
      atTop (𝓝 ((Q i).eval s)) := by
  have harg := ((tendsto_mul_sin_div (ε i * w i * s)).const_mul (ε i)).div_const (w i)
  have heq : ε i * (ε i * w i * s) / w i = s := by
    rw [← mul_assoc, ← mul_assoc, ← sq, hε, one_mul, mul_div_cancel_left₀ _ hw.ne']
  rw [heq] at harg
  have hweight := ((Profile.trig_contDiff (Profile.trig_weight m τ i)).continuous.tendsto
    (τ i)).comp (tendsto_node τ i (ε i * w i * s))
  rw [Profile.weight_self hD] at hweight
  simpa only [Profile.summand, Function.comp_apply, add_sub_cancel_left, mul_assoc, mul_one]
    using (((Q i).continuous.tendsto s).comp harg).mul hweight

/-- The circle profile recovers the prescribed polynomial at every fixed point
of the signed node coordinate. The hypothesis on m matches the trigonometric
degree estimate. The pointwise argument itself works for every natural m. -/
theorem tendsto_H (_hm : 2 ≤ m) (hD : ∀ i j, i ≠ j → 0 < Profile.D τ j (τ i))
    (hQ : ∀ i, (Q i).natDegree ≤ m) (hε : ∀ i, ε i ^ 2 = 1) (hw : ∀ i, 0 < w i)
    (i : Fin L) (s : ℝ) :
    Tendsto (fun N : ℝ => Profile.H m τ ε w Q N (τ i + ε i * w i * s / N))
      atTop (𝓝 ((Q i).eval s)) := by
  have hs : ∀ j : Fin L,
      Tendsto (fun N : ℝ => Profile.summand m τ ε w Q N j (τ i + ε i * w i * s / N))
        atTop (𝓝 (if i = j then (Q i).eval s else 0)) := by
    intro j
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl]
      exact tendsto_summand_self m Q hD i (hε i) (hw i) s
    · rw [ite_eq_right hij]
      exact tendsto_summand_other τ ε w hij (hQ j) _
  have hsum := tendsto_finsetSum Finset.univ (fun j _ => hs j)
  simpa [Profile.H] using (tendsto_baseline τ i (ε i * w i * s)).add hsum

end Periodic.NodeLimit
