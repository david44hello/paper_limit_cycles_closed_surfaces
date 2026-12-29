-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
public import Periodic.Profile
@[expose] public section
noncomputable section

open Real Set Filter Topology

namespace Periodic.ProfileTail

/-- A nonnegative polynomial of degree at least two controls the quadratic weight
on the entire line after adding one to allow for real zeros. -/
theorem quadratic_le_one_add_eval {p : Polynomial ℝ} (hp : ∀ x : ℝ, 0 ≤ p.eval x)
    (hd : 2 ≤ p.natDegree) :
    ∃ A : ℝ, 0 < A ∧ ∀ x : ℝ, 1 + x ^ 2 ≤ A * (1 + p.eval x) := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hd
  have hdeg : ((Polynomial.X : Polynomial ℝ) ^ 2).degree ≤ p.degree := by
    rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hp0]
    exact_mod_cast hd
  obtain ⟨a, ha, h⟩ := (Polynomial.isBigO_cobounded_of_degree_le hdeg).exists_pos
  -- Degree comparison bounds both tails at once.
  have hout : Bornology.IsCobounded {x : ℝ | x ^ 2 ≤ a * p.eval x} := by
    filter_upwards [h.bound] with x hx
    simpa only [Polynomial.eval_pow, Polynomial.eval_X, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg x), abs_of_nonneg (hp x)] using hx
  obtain ⟨R, hR⟩ := hout.compl.exists_norm_le
  refine ⟨1 + R ^ 2 + a, by positivity, fun x => ?_⟩
  have hx : x ^ 2 ≤ R ^ 2 + a * p.eval x := by
    by_cases he : x ^ 2 ≤ a * p.eval x
    · exact he.trans (le_add_of_nonneg_left (sq_nonneg R))
    · have hsmall : x ^ 2 ≤ R ^ 2 := by
        simpa only [Real.norm_eq_abs, sq_abs] using
          pow_le_pow_left₀ (norm_nonneg x) (hR x he) 2
      exact hsmall.trans (le_add_of_nonneg_right (mul_nonneg ha.le (hp x)))
  nlinarith only [hx, ha, mul_nonneg (show 0 ≤ 1 + R ^ 2 by positivity) (hp x)]

variable {L m : ℕ} {τ ε w : Fin L → ℝ} {Q : Fin L → Polynomial ℝ}

/-- The weight and the ratio of sine to its argument are both one at the
center of the chart. The same radius works for every rescaling. -/
theorem exists_node_radius (hD : ∀ i j, i ≠ j → 0 < Profile.D τ j (τ i))
    (m : ℕ) (i : Fin L) :
    ∃ h : ℝ, 0 < h ∧ ∀ d : ℝ, |d| < h →
      1 / 2 ≤ Profile.weight m τ i (τ i + d) ∧ 1 / 2 ≤ sinc d := by
  have hc : Continuous (fun d => Profile.weight m τ i (τ i + d)) := by
    exact (Profile.trig_contDiff (Profile.trig_weight m τ i)).continuous.comp
      (continuous_const.add continuous_id)
  have hw : ∀ᶠ d in 𝓝 (0 : ℝ), 1 / 2 < Profile.weight m τ i (τ i + d) :=
    hc.continuousAt.tendsto.eventually (lt_mem_nhds (by
      simp only [add_zero, Profile.weight_self hD]
      norm_num))
  have hs : ∀ᶠ d in 𝓝 (0 : ℝ), 1 / 2 < sinc d :=
    continuous_sinc.continuousAt.tendsto.eventually (lt_mem_nhds (by norm_num))
  obtain ⟨h, hh, hnear⟩ := Metric.eventually_nhds_iff.mp (hw.and hs)
  refine ⟨h, hh, fun d hd => ?_⟩
  obtain ⟨hw', hs'⟩ := hnear (y := d) (by simpa only [Real.dist_eq, sub_zero] using hd)
  exact ⟨hw'.le, hs'.le⟩

/-- In the rescaled chart the sign cancels and the polynomial sees the
rescaled coordinate multiplied by the continuous sine ratio. -/
private theorem scaled_argument {e v N : ℝ} (he : e ^ 2 = 1) (hv : 0 < v)
    (hN : 0 < N) (s : ℝ) :
    e * N * sin (e * v * s / N) / v = s * sinc (e * v * s / N) := by
  let d := e * v * s / N
  have hs : sin d = d * sinc d := by
    by_cases hd : d = 0
    · simp [hd]
    · rw [sinc_of_ne_zero hd, mul_div_cancel₀ _ hd]
  have hc : e * N * d / v = s := by
    calc
      _ = e ^ 2 * s := by
        unfold d
        field_simp
      _ = s := by rw [he, one_mul]
  change e * N * sin d / v = s * sinc d
  rw [hs, ← mul_assoc, mul_div_right_comm, hc]

/-- Uniform integrable majorant on the whole rescaled neighborhood of one node.
The radius is chosen before the scale, and the constant depends only on the
quadratic bound for the polynomial at this node. -/
theorem uniform_tail (_hm : 2 ≤ m)
    (hD : ∀ i j, i ≠ j → 0 < Profile.D τ j (τ i))
    (hQ : ∀ i x, 0 ≤ (Q i).eval x) (hdeg : ∀ i, 2 ≤ (Q i).natDegree)
    (hε : ∀ i, ε i ^ 2 = 1) (hw : ∀ i, 0 < w i) (i : Fin L) :
    ∃ h : ℝ, 0 < h ∧ ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 1 < N → ∀ s : ℝ,
      |ε i * w i * s / N| < h →
        1 / (1 + Profile.H m τ ε w Q N (τ i + ε i * w i * s / N)) ≤ C / (1 + s ^ 2) := by
  obtain ⟨h, hh, hnear⟩ := exists_node_radius hD m i
  obtain ⟨A, hA, hpoly⟩ := quadratic_le_one_add_eval (hQ i) (hdeg i)
  refine ⟨h, hh, 8 * A, by positivity, ?_⟩
  intro N hN s hs
  have hN0 : 0 < N := zero_lt_one.trans hN
  let d := ε i * w i * s / N
  let t := τ i + d
  let x := s * sinc d
  obtain ⟨hwgt, hsinc⟩ := hnear d hs
  -- The sine ratio costs at most a factor of four in the quadratic weight.
  have hscale : 1 + s ^ 2 ≤ 4 * (1 + x ^ 2) := by
    have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hsinc 2
    unfold x
    rw [mul_pow]
    nlinarith only [mul_le_mul_of_nonneg_left hsq (sq_nonneg s)]
  -- Keeping just the summand at this node costs at most another factor of two.
  have hterm : (Q i).eval x * Profile.weight m τ i t ≤ Profile.H m τ ε w Q N t := by
    have hle := Profile.summand_le_H hD hQ m ε w N i (τ i + d)
    rw [Profile.summand, add_sub_cancel_left, scaled_argument (hε i) (hw i) hN0 s] at hle
    exact hle
  have hcontrol : 1 + (Q i).eval x ≤ 2 * (1 + Profile.H m τ ε w Q N t) := by
    change 1 / 2 ≤ Profile.weight m τ i t at hwgt
    linarith only [hterm, mul_le_mul_of_nonneg_left hwgt (hQ i x)]
  have hpos := Profile.H_pos hD hQ m ε w hN0 t
  apply (div_le_div_iff₀ (add_pos one_pos hpos) (by positivity)).mpr
  rw [one_mul]
  calc
    1 + s ^ 2 ≤ 4 * (1 + x ^ 2) := hscale
    _ ≤ 4 * (A * (1 + (Q i).eval x)) := by gcongr; exact hpoly x
    _ ≤ 4 * (A * (2 * (1 + Profile.H m τ ε w Q N t))) := by gcongr
    _ = 8 * A * (1 + Profile.H m τ ε w Q N t) := by ring

/-- On a compact set missing all the nodes modulo the period, the product term
alone gives a uniform quadratic lower bound, including at antipodal points. -/
theorem away_from_nodes (hD : ∀ i j, i ≠ j → 0 < Profile.D τ j (τ i))
    (hQ : ∀ i x, 0 ≤ (Q i).eval x) (m : ℕ) (ε w : Fin L → ℝ)
    {K : Set ℝ} (hK : IsCompact K) (haway : ∀ t ∈ K, ∀ j, 0 < Profile.D τ j t) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℝ, ∀ t ∈ K, c * N ^ 2 ≤ Profile.H m τ ε w Q N t := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  have hc : Continuous (fun t => ∏ j, Profile.D τ j t ^ 2) := by
    unfold Profile.D
    fun_prop
  obtain ⟨u, hu, hmin⟩ := hK.exists_isMinOn hne hc.continuousOn
  refine ⟨∏ j, Profile.D τ j u ^ 2, Finset.prod_pos fun j _ =>
    pow_pos (haway u hu j) 2, fun N t ht => ?_⟩
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (hmin ht) (sq_nonneg N)).trans
    ((le_add_of_nonneg_left (by positivity)).trans (Profile.baseline_le_H hD hQ m ε w N t))

end Periodic.ProfileTail
