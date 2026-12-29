-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.PolarTube
public import Periodic.UniformSine
public import Periodic.SineAverage
@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Periodic

namespace Center
open Polar UniformSine

variable {d : ℕ} {A B : ℝ → ℝ} {l r κ ρ τ : ℝ} {v : Scalar}

def clockTest (v : Scalar) (κ τ : ℝ) : Scalar :=
  fun θ x => 1 / S (κ * (-cos θ + τ) * U0 (v x) θ)

theorem clock_smooth (hv : AbelTube A B l r v) (κ τ : ℝ)
    (p : Plane) (hp : p ∈ Icc 0 turn ×ˢ Icc l r) :
    ContDiffAt ℝ 2 (Function.uncurry (clockTest v κ τ)) p := by
  have hu : ContDiffAt ℝ 2 (fun z : Plane => U0 (v z.2) z.1) p := by
    apply ((hv _ hp.2).2.2 _ (t_neg_cos_mem p.1)).comp
      (f := fun z : Plane => (z.2, t (-cos z.1))) p
    unfold t
    fun_prop
  change ContDiffAt ℝ 2 (fun z : Plane => 1 / S (κ * (-cos z.1 + τ) * U0 (v z.2) z.1)) p
  refine contDiffAt_const.div ?_ (S_pos _).ne'
  unfold S
  fun_prop

theorem clock_eval (hv : AbelTube A B l r v) (κ τ : ℝ) (x : ℝ) (hx : x ∈ Icc l r) :
    target (clockTest v κ τ) x =
      1 / S (κ * (-1+τ) * x) + 1 / S (κ * (1+τ) * terminal v x) := by
  simp only [target,clockTest,U0_zero,U0_turn,U0_pi,terminal,(hv x hx).1,cos_zero,cos_pi,
    neg_neg,show cos turn = 1 from Real.cos_two_pi]
  ring

theorem average_time {U : FamilyPath} {x : ℝ}
    (he : EqOn (U 0 x) (U0 (v x)) (Icc 0 turn)) (d : ℕ) (A B : ℝ → ℝ)
    (κ ρ τ : ℝ) :
    ρ * polarTime d A B κ ρ τ U 0 x / π = average ρ (clockTest v κ τ) x := by
  rw [polarTime, average, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le turn_pos.le]
  intro θ hθ
  simp only [rate, Prod.fst_zero, Prod.snd_zero, W_zero_zero, X, Y, mul_one,zero_mul,
    add_zero, Real.sqrt_one, one_mul, neg_one_mul, he hθ, wt, clockTest]
  simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
  ring

theorem deriv_equal {f g : ℝ → ℝ} (hlr : l < r) (h : EqOn f g (Icc l r))
    (hf : ∀ x ∈ Icc l r, DifferentiableAt ℝ f x)
    (hg : ∀ x ∈ Icc l r, DifferentiableAt ℝ g x) :
    EqOn (deriv f) (deriv g) (Icc l r) := by
  intro x hx
  have hu := uniqueDiffOn_Icc hlr x hx
  exact UniqueDiffWithinAt.eq_deriv (Icc l r) hu
    ((hf x hx).hasDerivAt.hasDerivWithinAt.congr h.symm (h hx).symm)
    (hg x hx).hasDerivAt.hasDerivWithinAt

theorem clock_limit (hv : AbelTube A B l r v) (hlr : l < r) (hκ : 0 < κ) (τ : ℝ)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ T : ℝ → ℝ,
      (∀ x ∈ Icc l r, ContDiffAt ℝ 2 T x) →
      (∀ x ∈ Icc l r, ρ*T x/π = average ρ (clockTest v κ τ) x) →
      C2Close l r η (Scaled ρ κ T) (PeriodExpansion.g (terminal v) τ κ) := by
  let f := clockTest v κ τ
  have hs : ScalarLimit := fun {_} h => SineAverage.scalar h
  have hc := clock_smooth hv κ τ
  have lim := uniform_average_C2 hs hc (η*κ) (mul_pos hη hκ)
  filter_upwards [lim,eventually_mem_nhdsWithin] with ρ hclose hρ
  intro T hT he
  let g := PeriodExpansion.g (terminal v) τ κ
  have hgs (x) (hx : x ∈ Icc l r) : ContDiffAt ℝ 2 g x := by
    have ht := hv.smooth hx
    unfold g PeriodExpansion.g
    refine ((ContDiffAt.sub (ContDiffAt.add ?_ ?_) contDiffAt_const).div_const κ)
    · exact contDiffAt_const.div (by unfold S; fun_prop) (S_pos _).ne'
    · exact contDiffAt_const.div (by unfold S; fun_prop) (S_pos _).ne'
  have hts (x) (hx : x ∈ Icc l r) : ContDiffAt ℝ 2 (Scaled ρ κ T) x :=
    (((contDiffAt_const.mul (hT x hx)).div_const π).sub contDiffAt_const).div_const κ
  let F := fun x => average ρ f x - target f x
  let G := fun x => (Scaled ρ κ T x - g x) * κ
  have hfg : EqOn G F (Icc l r) := by
    intro x hx
    unfold G F f Scaled g PeriodExpansion.g
    rw [he x hx, clock_eval hv κ τ x hx]
    field_simp
    ring
  have hf1 (x) (hx : x ∈ Icc l r) : ∀ θ ∈ Icc 0 turn, ContDiffAt ℝ 1 (Function.uncurry f) (θ,x) :=
    fun θ hθ => (hc _ ⟨hθ,hx⟩).of_le (by norm_num)
  have hf2 (x) (hx : x ∈ Icc l r) : ∀ θ ∈ Icc 0 turn, ContDiffAt ℝ 2 (Function.uncurry f) (θ,x) :=
    fun θ hθ => hc _ ⟨hθ,hx⟩
  have hd₁ (x) (hx : x ∈ Icc l r) := (hasDerivAt_average hρ (hf1 x hx)).sub
    (hasDerivAt_target (hf1 x hx))
  have hd₂ (x) (hx : x ∈ Icc l r) := (hasDerivAt_deriv_average hρ (hf2 x hx)).sub
    (hasDerivAt_deriv_target (hf2 x hx))
  have diff {u : ℝ → ℝ} {x : ℝ} (h : ContDiffAt ℝ 2 u x) :=
    (h.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)
  have hg₁ (x) (hx : x ∈ Icc l r) :=
    (((hts x hx).differentiableAt (by norm_num)).hasDerivAt.sub
      ((hgs x hx).differentiableAt (by norm_num)).hasDerivAt).mul_const κ
  have hg₂ (x) (hx : x ∈ Icc l r) :=
    ((diff (hts x hx)).hasDerivAt.sub (diff (hgs x hx)).hasDerivAt).mul_const κ
  have h₁ := deriv_equal hlr hfg (fun x hx => (hg₁ x hx).differentiableAt)
    (fun x hx => (hd₁ x hx).differentiableAt)
  have hfg₁ : EqOn (fun x => (deriv (Scaled ρ κ T) x - deriv g x)*κ)
      (fun x => deriv (average ρ f) x - deriv (target f) x) (Icc l r) := by
    intro x hx
    exact (hg₁ x hx).deriv.symm.trans ((h₁ hx).trans (deriv_sub
      (hasDerivAt_average hρ (hf1 x hx)).differentiableAt (hasDerivAt_target (hf1 x hx)).differentiableAt))
  have h₂ := deriv_equal hlr hfg₁ (fun x hx => (hg₂ x hx).differentiableAt)
    (fun x hx => (hd₂ x hx).differentiableAt)
  intro x hx
  have hfg₂ : (deriv (deriv (Scaled ρ κ T)) x - deriv (deriv g) x)*κ =
      deriv (deriv (average ρ f)) x - deriv (deriv (target f)) x :=
    (hg₂ x hx).deriv.symm.trans ((h₂ hx).trans (deriv_sub
      (hasDerivAt_deriv_average hρ (hf2 x hx)).differentiableAt
      (hasDerivAt_deriv_target (hf2 x hx)).differentiableAt))
  have aux {a b : ℝ} (he : a*κ = b) (hh : |b| < η*κ) : |a| < η := by
    rw [← he, abs_mul,abs_of_pos hκ] at hh
    exact (mul_lt_mul_iff_left₀ hκ).mp hh
  obtain ⟨hval,hfirst,hsecond⟩ := hclose x hx
  exact ⟨aux (hfg hx) hval,aux (hfg₁ hx) hfirst,aux hfg₂ hsecond⟩

end Center

end Periodic
