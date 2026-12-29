-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Periodic.UniformSine

/-- Weight of the scaled time integral over a full turn. -/
def wt (ρ θ : ℝ) : ℝ := ρ / (Real.pi * (ρ ^ 2 + (Real.sin θ) ^ 2))

/-- Weighted angular integral with parameter `r`. -/
def average (ρ : ℝ) (f : Scalar) (r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..turn, wt ρ θ * f θ r

/-- The endpoint hits contribute half a mass each, the interior hit a full mass. -/
def target (f : Scalar) (r : ℝ) : ℝ := (f 0 r + f turn r) / 2 + f Real.pi r

/-- Scalar convergence against continuous tests on the closed angular interval. -/
def ScalarLimit : Prop :=
  ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 turn) →
    Tendsto (fun ρ : ℝ => ∫ θ in (0 : ℝ)..turn, wt ρ θ * f θ)
      (𝓝[>] 0) (𝓝 ((f 0 + f turn) / 2 + f Real.pi))

variable {ρ θ r l u : ℝ} {f : Scalar}

private theorem turn_nonneg : 0 ≤ turn := by unfold turn; positivity

private theorem pi_mem : Real.pi ∈ Icc 0 turn :=
  ⟨Real.pi_pos.le, by unfold turn; linarith [Real.pi_pos]⟩

private theorem contDiff_wt (hρ : 0 < ρ) (n : ℕ∞ω) : ContDiff ℝ n (wt ρ) := by
  unfold wt
  exact contDiff_const.div (by fun_prop) (fun θ => by positivity)

/-- Differentiating in the second coordinate lowers joint smoothness by one. -/
theorem contDiffAt_deriv_snd {n m : ℕ∞ω}
    (hf : ContDiffAt ℝ n (Function.uncurry f) (θ, r)) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (Function.uncurry (fun t => deriv (f t))) (θ, r) := by
  have hg : ContDiffAt ℝ n (Function.uncurry (fun p : Plane => f p.1)) ((θ, r), r) :=
    hf.comp ((θ, r), r) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact (hg.fderiv contDiffAt_snd hmn).clm_apply (contDiffAt_const (c := (1 : ℝ)))

/-- Compactness gives one parameter neighborhood valid for all angles. -/
private theorem eventually_smooth_slice {n : ℕ∞ω}
    (hf : ∀ θ ∈ Icc 0 turn, ContDiffAt ℝ n (Function.uncurry f) (θ, r)) (hn : n ≠ ∞) :
    ∀ᶠ s in 𝓝 r, ∀ θ ∈ Icc 0 turn, ContDiffAt ℝ n (Function.uncurry f) (θ, s) := by
  refine isCompact_Icc.eventually_forall_of_forall_eventually ?_
  intro θ hθ
  exact (continuous_swap.tendsto (r, θ)).eventually ((hf θ hθ).eventually hn)

private theorem smooth_integrand {n : ℕ∞ω} (hρ : 0 < ρ)
    (hf : ∀ θ ∈ Icc 0 turn, ContDiffAt ℝ n (Function.uncurry f) (θ, r)) (hn : n ≠ ∞) :
    ∃ U ∈ 𝓝 r, IsOpen U ∧ ContDiffOn ℝ n
      (Function.uncurry (fun s θ => wt ρ θ * f θ s)) (U ×ˢ uIcc 0 turn) := by
  obtain ⟨U, hU, ho, hr⟩ := mem_nhds_iff.mp (eventually_smooth_slice hf hn)
  refine ⟨U, ho.mem_nhds hr, ho, ?_⟩
  rw [uIcc_of_le turn_nonneg]
  rintro ⟨s, θ⟩ ⟨hs, hθ⟩
  have hd : ContDiffAt ℝ n (Function.uncurry f) (θ, s) := hU hs θ hθ
  exact (((contDiff_wt hρ n).comp contDiff_snd).contDiffAt.mul
    (hd.comp (s, θ) (f := Prod.swap) (contDiffAt_snd.prodMk contDiffAt_fst))).contDiffWithinAt

/-- At each positive scale the averaged function is C² in the parameter. -/
theorem contDiffAt_average (hρ : 0 < ρ)
    (hf : ∀ θ ∈ Icc 0 turn, ContDiffAt ℝ 2 (Function.uncurry f) (θ, r)) :
    ContDiffAt ℝ 2 (average ρ f) r := by
  obtain ⟨U, hr, ho, hU⟩ := smooth_integrand hρ hf (by simp)
  exact (ContDiffOn.parametric_intervalIntegral (μ := volume) (n := 2)
    (f := fun s θ => wt ρ θ * f θ s) ho hU).contDiffAt hr

private theorem hasDerivAt_slice
    (hf : ∀ θ ∈ Icc 0 turn, ContDiffAt ℝ 1 (Function.uncurry f) (θ, r))
    (θ : ℝ) (hθ : θ ∈ Icc 0 turn) : HasDerivAt (f θ) (deriv (f θ) r) r := by
  have hd : ContDiffAt ℝ 1 (f θ) r :=
    (hf θ hθ).comp r (f := fun s => (θ, s)) (contDiff_prodMk_right θ).contDiffAt
  exact hd.differentiableAt_one.hasDerivAt

/-- The angular weight is independent of the parameter, so the derivative passes
through the integral. Evaluation at one converts the Fréchet derivative to a scalar. -/
theorem hasDerivAt_average (hρ : 0 < ρ)
    (hf : ∀ θ ∈ Icc 0 turn, ContDiffAt ℝ 1 (Function.uncurry f) (θ, r)) :
    HasDerivAt (average ρ f) (average ρ (fun θ => deriv (f θ)) r) r := by
  obtain ⟨U, hr, _, hU⟩ := smooth_integrand hρ hf (by simp)
  let F : Scalar := fun s θ => wt ρ θ * f θ s
  refine (intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (μ := volume) (f := F) hr hU).hasDerivAt.congr_deriv ?_
  let L := (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).symm.toLinearIsometry
  change L (∫ θ in (0 : ℝ)..turn, fderiv ℝ (fun s => F s θ) r) = _
  rw [← L.intervalIntegral_comp_comm]
  refine intervalIntegral.integral_congr ?_
  rw [uIcc_of_le turn_nonneg]
  intro θ hθ
  exact ((hasDerivAt_slice hf θ hθ).const_mul (wt ρ θ)).deriv

/-- The three evaluations commute with parameter differentiation. -/
theorem hasDerivAt_target
    (hf : ∀ θ ∈ Icc 0 turn, ContDiffAt ℝ 1 (Function.uncurry f) (θ, r)) :
    HasDerivAt (target f) (target (fun θ => deriv (f θ)) r) r := by
  have h := hasDerivAt_slice hf
  exact (((h 0 (left_mem_Icc.mpr turn_nonneg)).add
    (h turn (right_mem_Icc.mpr turn_nonneg))).div_const 2).add (h Real.pi pi_mem)

/-- To differentiate a second time the first derivative formula must hold on a
neighborhood, even when the parameter is an endpoint of the given interval. -/
private theorem hasDerivAt_deriv_of_commute {A : Scalar → ℝ → ℝ}
    (hA : ∀ {g : Scalar} {s : ℝ},
      (∀ θ ∈ Icc 0 turn, ContDiffAt ℝ 1 (Function.uncurry g) (θ, s)) →
      HasDerivAt (A g) (A (fun θ => deriv (g θ)) s) s)
    (hf : ∀ θ ∈ Icc 0 turn, ContDiffAt ℝ 2 (Function.uncurry f) (θ, r)) :
    HasDerivAt (deriv (A f)) (A (fun θ => deriv (deriv (f θ))) r) r := by
  have hf₁ (θ) (hθ : θ ∈ Icc 0 turn) : ContDiffAt ℝ 1 (Function.uncurry f) (θ, r) :=
    (hf θ hθ).of_le (by norm_num)
  have hd (θ) (hθ : θ ∈ Icc 0 turn) :
      ContDiffAt ℝ 1 (Function.uncurry (fun t => deriv (f t))) (θ, r) :=
    contDiffAt_deriv_snd (hf θ hθ) (by norm_num)
  refine (hA hd).congr_of_eventuallyEq ?_
  filter_upwards [eventually_smooth_slice hf₁ (by simp)] with s hs
  exact (hA hs).deriv

theorem hasDerivAt_deriv_average (hρ : 0 < ρ)
    (hf : ∀ θ ∈ Icc 0 turn, ContDiffAt ℝ 2 (Function.uncurry f) (θ, r)) :
    HasDerivAt (deriv (average ρ f)) (average ρ (fun θ => deriv (deriv (f θ))) r) r :=
  hasDerivAt_deriv_of_commute (A := average ρ) (hasDerivAt_average hρ) hf

theorem hasDerivAt_deriv_target
    (hf : ∀ θ ∈ Icc 0 turn, ContDiffAt ℝ 2 (Function.uncurry f) (θ, r)) :
    HasDerivAt (deriv (target f)) (target (fun θ => deriv (deriv (f θ))) r) r :=
  hasDerivAt_deriv_of_commute (A := target) hasDerivAt_target hf

private theorem weighted_integral_mono {g k : ℝ → ℝ} (hρ : 0 < ρ)
    (hg : ContinuousOn g (Icc 0 turn)) (hk : ContinuousOn k (Icc 0 turn))
    (h : ∀ θ ∈ Icc 0 turn, g θ ≤ k θ) :
    (∫ θ in (0 : ℝ)..turn, wt ρ θ * g θ) ≤ ∫ θ in (0 : ℝ)..turn, wt ρ θ * k θ := by
  have hw : ContinuousOn (wt ρ) (Icc 0 turn) := (contDiff_wt hρ 0).continuous.continuousOn
  refine intervalIntegral.integral_mono_on turn_nonneg
    ((hw.mul hg).intervalIntegrable_of_Icc turn_nonneg)
    ((hw.mul hk).intervalIntegrable_of_Icc turn_nonneg) ?_
  intro θ hθ
  exact mul_le_mul_of_nonneg_left (h θ hθ) (by unfold wt; positivity)

/-- Nearby parameter slices lie between constant translates of a fixed slice.
The scalar limit shifts by twice the translation, giving uniform bounds on this
neighborhood. Compactness then makes the convergence uniform on the interval. -/
theorem uniform_average (hscalar : ScalarLimit)
    (hf : ContinuousOn (Function.uncurry f) (Icc 0 turn ×ˢ Icc l u)) :
    ∀ η > (0 : ℝ), ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ r ∈ Icc l u,
      |average ρ f r - target f r| < η := by
  have hc (r : ℝ) (hr : r ∈ Icc l u) : ContinuousOn (fun θ => f θ r) (Icc 0 turn) :=
    hf.comp (Continuous.prodMk_left r).continuousOn fun _ hθ => ⟨hθ, hr⟩
  have hu : UniformContinuousOn (Function.uncurry (fun s θ => f θ s))
      (Icc l u ×ˢ Icc 0 turn) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (hf.comp continuous_swap.continuousOn fun _ h => ⟨h.2, h.1⟩)
  suffices h : TendstoUniformlyOn (fun ρ => average ρ f) (target f) (𝓝[>] 0) (Icc l u) by
    simpa only [Real.dist_eq, abs_sub_comm (target f _)] using Metric.tendstoUniformlyOn_iff.mp h
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc,
    Metric.tendstoLocallyUniformlyOn_iff]
  intro η hη r hr
  let δ := η / 6
  have hδ : 0 < δ := by unfold δ; positivity
  have hnear := Metric.tendstoUniformlyOn_iff.mp
    (hu.tendstoUniformlyOn (F := fun s θ => f θ s) hr) δ hδ
  simp only [Real.dist_eq, abs_lt] at hnear
  refine ⟨_, inter_mem self_mem_nhdsWithin hnear, ?_⟩
  have hshift (c : ℝ) :
      Tendsto (fun ρ : ℝ => ∫ θ in (0 : ℝ)..turn, wt ρ θ * (f θ r + c))
        (𝓝[>] 0) (𝓝 (target f r + 2 * c)) := by
    rw [show target f r + 2 * c =
      (f 0 r + c + (f turn r + c)) / 2 + (f Real.pi r + c) by unfold target; ring]
    exact hscalar ((hc r hr).add continuousOn_const)
  filter_upwards [self_mem_nhdsWithin,
    (hshift (-δ)).eventually (lt_mem_nhds (show target f r - 3 * δ < _ by linarith)),
    (hshift δ).eventually (gt_mem_nhds (show _ < target f r + 3 * δ by linarith))]
    with ρ hρ hlo hhi
  rintro s ⟨hs, hclose⟩
  have h₁ : target f r - 3 * δ < average ρ f s := by
    refine hlo.trans_le (weighted_integral_mono hρ ((hc r hr).add continuousOn_const)
      (hc s hs) ?_)
    intro θ hθ
    linarith only [(hclose θ hθ).2]
  have h₂ : average ρ f s < target f r + 3 * δ := by
    refine lt_of_le_of_lt (weighted_integral_mono hρ (hc s hs)
      ((hc r hr).add continuousOn_const) ?_) hhi
    intro θ hθ
    change f θ s ≤ f θ r + δ
    linarith only [(hclose θ hθ).1]
  have h₀ := hclose 0 (left_mem_Icc.mpr turn_nonneg)
  have hπ := hclose Real.pi pi_mem
  have ht := hclose turn (right_mem_Icc.mpr turn_nonneg)
  rw [Real.dist_eq, abs_lt]
  unfold target at h₁ h₂ ⊢
  have hηδ : η = 6 * δ := by unfold δ; ring
  constructor <;> linarith only [h₀, hπ, ht, h₁, h₂, hηδ, hδ]

/-- The polar time integral converges in C² on the parameter interval. Ambient
smoothness on the rectangle gives ordinary two-sided derivatives at both ends. -/
theorem uniform_average_C2 (hscalar : ScalarLimit)
    (hf : ∀ p ∈ Icc 0 turn ×ˢ Icc l u, ContDiffAt ℝ 2 (Function.uncurry f) p) :
    ∀ η > (0 : ℝ), ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ r ∈ Icc l u,
      |average ρ f r - target f r| < η ∧
      |deriv (average ρ f) r - deriv (target f) r| < η ∧
      |deriv (deriv (average ρ f)) r - deriv (deriv (target f)) r| < η := by
  have hd (p) (hp : p ∈ Icc 0 turn ×ˢ Icc l u) :
      ContDiffAt ℝ 1 (Function.uncurry (fun θ => deriv (f θ))) p :=
    contDiffAt_deriv_snd (hf p hp) (by norm_num)
  have hd₂ (p) (hp : p ∈ Icc 0 turn ×ˢ Icc l u) :
      ContDiffAt ℝ 0 (Function.uncurry (fun θ => deriv (deriv (f θ)))) p :=
    contDiffAt_deriv_snd (hd p hp) (by simp)
  intro η hη
  have conv {g : Scalar} {n : ℕ∞ω}
      (hg : ∀ p ∈ Icc 0 turn ×ˢ Icc l u, ContDiffAt ℝ n (Function.uncurry g) p) :=
    uniform_average hscalar (f := g) (l := l) (u := u)
      (fun p hp => (hg p hp).continuousAt.continuousWithinAt) η hη
  filter_upwards [self_mem_nhdsWithin, conv hf, conv hd, conv hd₂] with ρ hρ h₀ h₁ h₂
  intro r hr
  have hs (θ) (hθ : θ ∈ Icc 0 turn) := hf (θ, r) ⟨hθ, hr⟩
  have hs₁ (θ) (hθ : θ ∈ Icc 0 turn) : ContDiffAt ℝ 1 (Function.uncurry f) (θ, r) :=
    (hs θ hθ).of_le (by norm_num)
  refine ⟨h₀ r hr, ?_, ?_⟩
  · rw [(hasDerivAt_average hρ hs₁).deriv, (hasDerivAt_target hs₁).deriv]
    exact h₁ r hr
  · rw [(hasDerivAt_deriv_average hρ hs).deriv, (hasDerivAt_deriv_target hs).deriv]
    exact h₂ r hr

end Periodic.UniformSine
