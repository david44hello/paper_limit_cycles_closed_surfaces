-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Periodic.ZeroSign

/-- A family of fixed values obtained by dividing by a factor tending to one
contradicts isolation if the factor differs from one for positive parameters. -/
private theorem not_isolated_of_div {s : ℝ → Prop} {x : ℝ} (hx : x ≠ 0)
    (D : ℝ → ℝ) (hc : ContinuousAt D 0) (h0 : D 0 = 1)
    (hmove : ∀ δ > 0, D δ ≠ 1)
    (hmem : s x → ∀ᶠ δ in 𝓝[>] (0 : ℝ), s (x / D δ)) :
    ¬ Isolated s x := by
  rintro ⟨hs, hiso⟩
  have hlim : Tendsto D (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa only [h0] using tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) hc.tendsto
  have hpunct : Tendsto (fun δ => x / D δ) (𝓝[>] (0 : ℝ)) (𝓝[≠] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [div_one] using! (tendsto_const_nhds (x := x)).div hlim one_ne_zero
    · filter_upwards [self_mem_nhdsWithin, hlim.eventually_ne one_ne_zero] with δ hδ hn
      change x / D δ ≠ x
      intro he
      apply hmove δ hδ
      apply mul_left_cancel₀ hx
      rw [mul_one, ← (div_eq_iff hn).mp he]
  obtain ⟨δ, hδ, hn⟩ := ((hmem hs).and (hpunct.eventually hiso)).exists
  exact hn hδ

/-- When the cubic coefficient vanishes, a nonzero periodic value is never isolated. -/
theorem not_isolated_fixed_zero_left (h : ℝ → ℝ) (x : ℝ) (hx : x ≠ 0) :
    ¬ Isolated (Fixed (abel (fun _ => 0) h) turn) x := by
  refine not_isolated_of_div hx (fun δ => 1 + δ * x) (by fun_prop) (by simp) ?_ ?_
  · intro δ hδ
    simpa using mul_ne_zero hδ.ne' hx
  rintro ⟨u, hu, hu0, huT⟩
  -- A lower bound on the entire graph keeps the denominator positive for small δ.
  have hc : ContinuousOn u (Icc 0 turn) :=
    fun t ht => (hu t ht).continuousAt.continuousWithinAt
  obtain ⟨m, hm⟩ := isCompact_Icc.bddBelow_image hc
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < 1 + δ * m := by
    have hcont : ContinuousAt (fun δ : ℝ => 1 + δ * m) 0 := by fun_prop
    exact (continuousAt_const.eventually_lt hcont (by simp)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hsmall] with δ hδ hpos
  change 0 < δ at hδ
  refine ⟨fun t => u t / (1 + δ * u t), ?_, by simp only [hu0], by simp only [huT]⟩
  intro t ht
  have hp : 0 < 1 + δ * u t := by
    apply hpos.trans_le
    gcongr
    exact hm (mem_image_of_mem u ht)
  have du := hu t ht
  have dd := (du.const_mul δ).const_add 1
  refine (du.fun_div dd hp.ne').congr_deriv ?_
  simp only [abel, zero_mul, zero_add, div_pow]
  ring

/-- When the quadratic coefficient vanishes, a nonzero periodic value is never isolated. -/
theorem not_isolated_fixed_zero_right (h : ℝ → ℝ) (x : ℝ) (hx : x ≠ 0) :
    ¬ Isolated (Fixed (abel h (fun _ => 0)) turn) x := by
  refine not_isolated_of_div hx (fun δ => √(1 + δ * x ^ 2)) (by fun_prop) (by simp) ?_ ?_
  · intro δ hδ
    simpa [Real.sqrt_eq_one] using mul_ne_zero hδ.ne' (pow_ne_zero 2 hx)
  rintro ⟨u, hu, hu0, huT⟩
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  change 0 < δ at hδ
  refine ⟨fun t => u t / √(1 + δ * u t ^ 2), ?_, by simp only [hu0], by simp only [huT]⟩
  intro t ht
  -- Here the radicand is positive for every positive parameter.
  have hp : 0 < 1 + δ * u t ^ 2 := by positivity
  have hs := Real.sqrt_pos.mpr hp
  have du := hu t ht
  have dd := (((du.fun_pow 2).const_mul δ).const_add 1).sqrt hp.ne'
  refine (du.fun_div dd hs.ne').congr_deriv ?_
  simp only [abel, zero_mul, add_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  rw [Real.sq_sqrt (by positivity)]
  ring

end Periodic.ZeroSign
