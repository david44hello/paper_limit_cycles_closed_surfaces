-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
@[expose] public section
noncomputable section
open Real Set Filter Topology MeasureTheory

namespace Periodic.SineAverage

/-- The normalized time weight near the zeros of the sine. -/
def weight (ρ θ : ℝ) : ℝ := ρ / (π * (ρ ^ 2 + (sin θ) ^ 2))

private theorem continuousOn_weight_mul {f : ℝ → ℝ} {s : Set ℝ} (hf : ContinuousOn f s)
    {ρ : ℝ} (hρ : 0 < ρ) : ContinuousOn (fun θ => weight ρ θ * f θ) s := by
  have hw : Continuous (weight ρ) := by
    unfold weight
    exact continuous_const.div (by fun_prop) (fun θ => by positivity)
  exact hw.continuousOn.mul hf

/-- The quarter-interval integrand in the variable x = θ / ρ, extended by zero. -/
private def scaled (f : ℝ → ℝ) (ρ : ℝ) : ℝ → ℝ :=
  (Ioc 0 (π / 2 / ρ)).indicator fun x => ρ * (weight ρ (ρ * x) * f (ρ * x))

private theorem scaled_eq (f : ℝ → ℝ) {ρ x : ℝ} (hρ : 0 < ρ)
    (hx : x ∈ Ioc 0 (π / 2 / ρ)) :
    scaled f ρ x = f (ρ * x) / π * (1 + (sin (ρ * x) / ρ) ^ 2)⁻¹ := by
  rw [scaled, indicator_of_mem hx, weight]
  field_simp

private theorem integral_scaled (f : ℝ → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    (∫ x in Ioi (0 : ℝ), scaled f ρ x) = ∫ θ in (0 : ℝ)..π / 2, weight ρ θ * f θ := by
  rw [scaled, setIntegral_indicator measurableSet_Ioc,
    inter_eq_self_of_subset_right Ioc_subset_Ioi_self,
    ← intervalIntegral.integral_of_le (show 0 ≤ π / 2 / ρ by positivity),
    intervalIntegral.integral_const_mul, ← smul_eq_mul,
    intervalIntegral.smul_integral_comp_mul_left (fun θ => weight ρ θ * f θ),
    mul_zero, mul_div_cancel₀ _ hρ.ne']

private theorem scaled_measurable {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 (π / 2)))
    {ρ : ℝ} (hρ : 0 < ρ) :
    AEStronglyMeasurable (scaled f ρ) (volume.restrict (Ioi 0)) := by
  have hm : MapsTo (fun x => ρ * x) (Ioc 0 (π / 2 / ρ)) (Icc 0 (π / 2)) :=
    fun _ hx => ⟨(mul_pos hρ hx.1).le, (le_div_iff₀' hρ).mp hx.2⟩
  apply AEStronglyMeasurable.restrict
  rw [scaled, aestronglyMeasurable_indicator_iff measurableSet_Ioc]
  exact (continuousOn_const.mul ((continuousOn_weight_mul hf hρ).comp
    (continuous_const.mul continuous_id).continuousOn hm)).aestronglyMeasurable measurableSet_Ioc

/-- The chord bound on sine gives an integrable majorant independent of ρ. -/
private theorem scaled_bound {f : ℝ → ℝ} {M : ℝ} (hM : ∀ θ ∈ Icc 0 (π / 2), ‖f θ‖ ≤ M)
    {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ) :
    ‖scaled f ρ x‖ ≤ M / π * (1 + (2 / π * x) ^ 2)⁻¹ := by
  have hM₀ := (norm_nonneg _).trans (hM 0 ⟨le_rfl, pi_div_two_pos.le⟩)
  by_cases hx : x ∈ Ioc 0 (π / 2 / ρ)
  · have hθ : ρ * x ∈ Icc 0 (π / 2) :=
      ⟨(mul_pos hρ hx.1).le, (le_div_iff₀' hρ).mp hx.2⟩
    have hsin : 2 / π * x ≤ sin (ρ * x) / ρ := by
      rw [le_div_iff₀' hρ, mul_left_comm]
      exact mul_le_sin hθ.1 hθ.2
    rw [scaled_eq f hρ hx, norm_mul, norm_div, Real.norm_of_nonneg pi_pos.le,
      Real.norm_of_nonneg (show 0 ≤ (1 + (sin (ρ * x) / ρ) ^ 2)⁻¹ by positivity)]
    have hx₀ := hx.1
    exact mul_le_mul (div_le_div_of_nonneg_right (hM _ hθ) pi_pos.le)
      (inv_anti₀ (by positivity) (add_le_add_right (pow_le_pow_left₀ (by positivity) hsin 2) _))
      (by positivity) (by positivity)
  · rw [scaled, indicator_of_notMem hx, norm_zero]
    positivity

private theorem scaled_tendsto {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 (π / 2)))
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun ρ => scaled f ρ x) (𝓝[>] 0) (𝓝 (f 0 / π * (1 + x ^ 2)⁻¹)) := by
  have hθ : Tendsto (fun ρ : ℝ => ρ * x) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun ρ : ℝ => ρ) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hid.mul_const x
  have hsmall : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ρ * x ∈ Icc 0 (π / 2) := by
    filter_upwards [self_mem_nhdsWithin, hθ.eventually (gt_mem_nhds pi_div_two_pos)]
      with ρ hρ hlt
    exact ⟨(mul_pos hρ hx).le, hlt.le⟩
  have hfx : Tendsto (fun ρ : ℝ => f (ρ * x)) (𝓝[>] 0) (𝓝 (f 0)) :=
    (hf 0 ⟨le_rfl, pi_div_two_pos.le⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hθ hsmall)
  have hs : Tendsto (fun ρ : ℝ => sin (ρ * x) / ρ) (𝓝[>] 0) (𝓝 x) := by
    have h := ((continuous_sinc.tendsto 0).comp hθ).mul_const x
    rw [sinc_zero, one_mul] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    change 0 < ρ at hρ
    rw [Function.comp_apply, sinc_of_ne_zero (mul_pos hρ hx).ne']
    field_simp
  refine ((hfx.div_const π).mul
    ((tendsto_const_nhds.add (hs.pow 2)).inv₀ (by positivity))).congr' ?_
  filter_upwards [self_mem_nhdsWithin, hsmall] with ρ hρ hmem
  exact (scaled_eq f hρ ⟨hx, (le_div_iff₀' hρ).mpr hmem.2⟩).symm

/-- Each side of a zero contributes half the value at the zero. -/
private theorem quarter {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 (π / 2))) :
    Tendsto (fun ρ : ℝ => ∫ θ in (0 : ℝ)..π / 2, weight ρ θ * f θ)
      (𝓝[>] 0) (𝓝 (f 0 / 2)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hlim : Tendsto (fun ρ => ∫ x in Ioi (0 : ℝ), scaled f ρ x) (𝓝[>] 0)
      (𝓝 (∫ x in Ioi (0 : ℝ), f 0 / π * (1 + x ^ 2)⁻¹)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x : ℝ => M / π * (1 + (2 / π * x) ^ 2)⁻¹) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ρ hρ using scaled_measurable hf hρ
    · filter_upwards [self_mem_nhdsWithin] with ρ hρ
      exact ae_of_all _ (scaled_bound hM hρ)
    · exact ((integrable_inv_one_add_mul_sq (b := 2 / π) (by positivity)).const_mul
        (M / π)).integrableOn
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using scaled_tendsto hf hx
  rw [integral_const_mul, integral_Ioi_inv_one_add_sq, arctan_zero, sub_zero,
    show f 0 / π * (π / 2) = f 0 / 2 by field_simp] at hlim
  exact hlim.congr' (eventually_mem_nhdsWithin.mono fun _ hρ => integral_scaled f hρ)

/-- For a symmetric weight, reflection converts the second half of the interval
to another integral on the first half, with the test function reversed. -/
private theorem reflect {b : ℝ} (hb : 0 < b)
    (hsin : ∀ θ, (sin (b - θ)) ^ 2 = (sin θ) ^ 2)
    (L : (ℝ → ℝ) → ℝ)
    (h : ∀ g : ℝ → ℝ, ContinuousOn g (Icc 0 (b / 2)) →
      Tendsto (fun ρ : ℝ => ∫ θ in (0 : ℝ)..b / 2, weight ρ θ * g θ)
        (𝓝[>] 0) (𝓝 (L g)))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 b)) :
    Tendsto (fun ρ : ℝ => ∫ θ in (0 : ℝ)..b, weight ρ θ * f θ)
      (𝓝[>] 0) (𝓝 (L f + L (fun θ => f (b - θ)))) := by
  have h₀ := (half_pos hb).le
  have h₁ := half_le_self hb.le
  have hleft := h f (hf.mono (Icc_subset_Icc_right h₁))
  have hright := h (fun θ => f (b - θ))
    (hf.comp (continuousOn_const.sub continuousOn_id) fun θ hθ =>
      ⟨sub_nonneg.mpr (hθ.2.trans h₁), sub_le_self _ hθ.1⟩)
  refine (hleft.add hright).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  have hc := continuousOn_weight_mul hf hρ
  have heq := intervalIntegral.integral_comp_sub_left (a := 0) (b := b / 2)
    (fun θ => weight ρ θ * f θ) b
  have hw : ∀ θ, weight ρ (b - θ) = weight ρ θ := by
    intro θ
    rw [weight, weight, hsin]
  simp only [hw, sub_zero, show b - b / 2 = b / 2 by ring] at heq
  rw [heq]
  exact intervalIntegral.integral_add_adjacent_intervals
    ((hc.mono (Icc_subset_Icc_right h₁)).intervalIntegrable_of_Icc h₀)
    ((hc.mono (Icc_subset_Icc_left h₀)).intervalIntegrable_of_Icc h₁)

private theorem half {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 π)) :
    Tendsto (fun ρ : ℝ => ∫ θ in (0 : ℝ)..π, weight ρ θ * f θ)
      (𝓝[>] 0) (𝓝 (f 0 / 2 + f π / 2)) := by
  simpa only [sub_zero] using reflect pi_pos (fun θ => by rw [sin_pi_sub])
    (fun g => g 0 / 2) (fun _ hg => quarter hg) hf

/-- Over a full turn, the two endpoints each have limiting mass one half
and the interior zero at π has limiting mass one. -/
theorem scalar {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 turn)) :
    Tendsto (fun ρ : ℝ => ∫ θ in (0 : ℝ)..turn, weight ρ θ * f θ)
      (𝓝[>] 0) (𝓝 ((f 0 + f turn) / 2 + f π)) := by
  have h := reflect (show 0 < turn by unfold turn; positivity)
    (fun θ => by rw [turn, sin_two_pi_sub, neg_sq]) (fun g => g 0 / 2 + g π / 2)
    (by rw [show turn / 2 = π by unfold turn; ring]; exact fun _ hg => half hg) hf
  simpa only [sub_zero, show turn - π = π by unfold turn; ring,
    show f 0 / 2 + f π / 2 + (f turn / 2 + f π / 2) = (f 0 + f turn) / 2 + f π by ring] using h

end Periodic.SineAverage
