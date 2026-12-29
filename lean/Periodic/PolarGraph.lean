-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
public import Periodic.Polar
public import Periodic.Clock
public import Periodic.Ordering
public import Periodic.Extension
public import Periodic.CenterCounts
@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Periodic.PolarGraph
open Periodic.Center Periodic.Polar

/-- A radial solution on one turn with positive squared radius and angular speed. -/
def good (d : ℕ) (A B : ℝ → ℝ) (δ ε : ℝ) (u : ℝ → ℝ) : Prop :=
  Solves (G d A B δ ε) 0 turn u ∧
    ∀ θ ∈ Icc 0 turn, 0 < 1 + ε * u θ ∧ 0 < W d A B δ ε θ (u θ)

/-- Elapsed time for one turn in the original field. -/
def period (d : ℕ) (A B : ℝ → ℝ) (κ δ ε ρ τ : ℝ) (u : ℝ → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..turn, (rate d A B κ δ ε ρ τ θ (u θ))⁻¹

variable {d : ℕ} {A B : ℝ → ℝ} {κ δ ε ρ τ : ℝ} {u : ℝ → ℝ}

/-- Reflection reverses both the angle and the sign of the radial equation. -/
theorem good.reflect (hu : good d A B δ ε u) :
    good d A B δ ε (fun θ => u (turn - θ)) := by
  have hmem (θ : ℝ) (hθ : θ ∈ Icc 0 turn) : turn - θ ∈ Icc 0 turn :=
    ⟨sub_nonneg.mpr hθ.2, sub_le_self _ hθ.1⟩
  constructor
  · intro θ hθ
    have hd := (hu.1 _ (hmem θ hθ)).comp θ ((hasDerivAt_id' θ).const_sub turn)
    simpa only [Function.comp_def, G_turn_sub, mul_neg_one, neg_neg] using hd
  · intro θ hθ
    simpa only [W_turn_sub] using hu.2 _ (hmem θ hθ)

/-- Fixing the perturbation parameters gives analyticity in angle and scaled
radius at every point of the graph. -/
theorem good.analyticAt (hu : good d A B δ ε u) (hA : Poly d A) (hB : Poly d B) :
    ∀ θ ∈ Icc 0 turn, AnalyticAt ℝ (Function.uncurry (G d A B δ ε)) (θ, u θ) := by
  intro θ hθ
  obtain ⟨hr, hw⟩ := hu.2 θ hθ
  exact (G_analyticAt hA hB hr hw).curry_right.curry_right

/-- At the half turn the solution agrees with its reflection. Strict order
preservation excludes either strict order of their initial values. -/
theorem good.closed (hu : good d A B δ ε u) (hA : Poly d A) (hB : Poly d B) :
    u turn = u 0 := by
  have hπ : π ∈ Icc (0 : ℝ) turn := ⟨pi_pos.le, by unfold turn; linarith [pi_pos]⟩
  have hfix : turn - π = π := by unfold turn; ring
  have hv := hu.reflect
  rcases lt_trichotomy (u turn) (u 0) with h | h | h
  · have hlt := order_paths hv.1 hu.1 (hv.analyticAt hA hB) (by simpa using h) π hπ
    exact (hlt.ne (congrArg u hfix)).elim
  · exact h
  · have hlt := order_paths hu.1 hv.1 (hu.analyticAt hA hB) (by simpa using h) π hπ
    exact (hlt.ne (congrArg u hfix).symm).elim

/-- The periodic continuation stays in the domain of the polar coordinates.
The same representative of the angle is used for the radius and for the speed. -/
theorem good.extend (hu : good d A B δ ε u) (hA : Poly d A) (hB : Poly d B) :
    ∃ v : ℝ → ℝ, EqOn v u (Icc 0 turn) ∧ Function.Periodic v turn ∧
      (∀ θ, HasDerivAt v (G d A B δ ε θ (v θ)) θ) ∧
      ∀ θ, 0 < 1 + ε * v θ ∧ 0 < W d A B δ ε θ (v θ) := by
  have hG (x : ℝ) : Function.Periodic (fun θ => G d A B δ ε θ x) turn := by
    intro θ
    simp only [G, W, X, Y, turn, cos_add_two_pi, sin_add_two_pi]
  obtain ⟨v, heq, hp, hd, _⟩ := extend_closed two_pi_pos hG hu.1 (hu.closed hA hB)
  refine ⟨v, heq, hp, hd, fun θ => ?_⟩
  obtain ⟨s, hs, hred⟩ := periodic_reduce (T := turn) two_pi_pos θ
  have hW (x : ℝ) : Function.Periodic (fun t => W d A B δ ε t x) turn := by
    intro t
    simp only [W, X, turn, cos_add_two_pi]
  have hw : W d A B δ ε θ (u s) = W d A B δ ε s (u s) := hred _ (hW (u s))
  rw [hred v hp, heq hs, hw]
  exact hu.2 s hs

/-- Only values on the original closed turn enter the elapsed time. -/
theorem period_congr {v : ℝ → ℝ} (heq : EqOn v u (Icc 0 turn)) :
    period d A B κ δ ε ρ τ v = period d A B κ δ ε ρ τ u := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (show 0 ≤ turn from two_pi_pos.le)]
  intro θ hθ
  simp only [heq hθ]

/-- The periodic radial graph gives a single orbit. Its first return time
is the reciprocal speed integral over the original solution. -/
theorem good.orbit (hu : good d A B δ ε u) (hA : Poly d A) (hB : Poly d B)
    (κ τ : ℝ) (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ R : ℝ → ℝ, Function.Periodic R turn ∧ (∀ θ, 0 < R θ) ∧
      R 0 = √(1 + ε * u 0) ∧
      OrbitAt (field d A B κ δ ε ρ τ) (-√(1 + ε * u 0), 0)
        (period d A B κ δ ε ρ τ u) (range (Clock.clockwise R)) := by
  obtain ⟨v, heq, hp, hd, hpos⟩ := hu.extend hA hB
  let R (θ : ℝ) := √(1 + ε * v θ)
  let w (θ : ℝ) := rate d A B κ δ ε ρ τ θ (v θ)
  have hR : Function.Periodic R turn := hp.comp (fun x => √(1 + ε * x))
  have hr (θ : ℝ) : 0 < R θ := sqrt_pos.mpr (hpos θ).1
  have hzero : R 0 = √(1 + ε * u 0) := by
    unfold R
    rw [heq (left_mem_Icc.mpr two_pi_pos.le)]
  have hw : Function.Periodic w turn := by
    intro θ
    unfold w
    rw [hp θ]
    simp only [rate, W, X, Y, turn, cos_add_two_pi, sin_add_two_pi]
  have hc : Continuous w := by
    refine continuous_iff_continuousAt.mpr fun θ => ?_
    have ha : ContinuousAt (fun p : ℝ × ℝ => rate d A B κ δ ε ρ τ p.1 p.2) (θ, v θ) :=
      (rate_analyticAt hA hB κ ρ τ δ θ (hpos θ).1).curry_right.curry_right.continuousAt
    have hc' := ha.comp (f := fun s => (s, v s)) (continuousAt_id.prodMk (hd θ).continuousAt)
    exact hc'
  have hspeed (θ : ℝ) : 0 < w θ := rate_pos κ τ hρ (hpos θ).2
  refine ⟨R, hR, hr, hzero, ?_⟩
  rw [← hzero, ← period_congr heq]
  exact Clock.orbitOfClockwise hR hr hw hc hspeed fun θ =>
    hasDerivAt_Z_field κ τ (hd θ) (hpos θ).1 (hpos θ).2 hε hρ

/-- At the negative axis the vertical velocity is radius times angular speed.
The radial part of the angular derivative has zero vertical component there. -/
theorem good.snd_pos (hu : good d A B δ ε u) (κ τ : ℝ) (hε : 0 < ε) (hρ : 0 < ρ) :
    0 < (field d A B κ δ ε ρ τ (-√(1 + ε * u 0), 0)).2 := by
  have h0 : (0 : ℝ) ∈ Icc 0 turn := left_mem_Icc.mpr two_pi_pos.le
  obtain ⟨hr, hw⟩ := hu.2 0 h0
  have hd := hu.1 0 h0
  have hspeed := rate_pos κ τ hρ hw
  have hvel := (hasDerivAt_Z hd hr).unique (hasDerivAt_Z_field κ τ hd hr hw hε hρ)
  have he := (eq_inv_smul_iff₀ hspeed.ne').mp hvel
  have hs : (field d A B κ δ ε ρ τ (-√(1 + ε * u 0), 0)).2 =
      rate d A B κ δ ε ρ τ 0 (u 0) * √(1 + ε * u 0) := by
    simpa [Z, X, Y] using congrArg Prod.snd he.symm
  exact hs.symm ▸ mul_pos hspeed (sqrt_pos.mpr hr)

/-- The initial scaled radius parametrizes a smooth transversal on the negative axis. -/
theorem good.transverse (hu : good d A B δ ε u) (κ τ : ℝ) (hε : 0 < ε) (hρ : 0 < ρ) :
    Transverse (field d A B κ δ ε ρ τ) (fun z => (-√(1 + ε * z), 0)) (u 0) := by
  have hr := (hu.2 0 (left_mem_Icc.mpr two_pi_pos.le)).1
  have hs : ContDiffAt ℝ 2 (fun z : ℝ => 1 + ε * z) (u 0) := by fun_prop
  refine ⟨(hs.sqrt hr.ne').neg.prodMk contDiffAt_const, ?_⟩
  have hd : HasDerivAt (fun z : ℝ => 1 + ε * z) ε (u 0) := by
    simpa using ((hasDerivAt_id' (u 0)).const_mul ε).const_add 1
  have hq := ((hd.sqrt hr.ne').neg.prodMk (hasDerivAt_const (u 0) (0 : ℝ))).deriv
  simp only [Pi.neg_apply] at hq
  rw [hq]
  simp only [zero_mul, sub_zero]
  exact mul_ne_zero (neg_ne_zero.mpr (div_pos hε (mul_pos two_pos (sqrt_pos.mpr hr))).ne')
    (hu.snd_pos κ τ hε hρ).ne'

/-- The negative axis distinguishes the orbits by their initial radii.
Regularity of the period in this coordinate gives a family of period charts.
The sign condition on the angular speed is already part of goodness, so the
argument needs no further estimate in terms of δ. -/
theorem chart_family (hA : Poly d A) (hB : Poly d B) (_hδ : 0 < δ) (hε : 0 < ε)
    (hρ : 0 < ρ) (κ τ : ℝ) {l r : ℝ} (hl : 0 < l) (U : Scalar)
    (hU : ∀ x ∈ Ioo l r, U x 0 = x ∧ good d A B δ ε (U x))
    (hT : ∀ x ∈ Ioo l r, ContDiffAt ℝ 2 (fun z => period d A B κ δ ε ρ τ (U z)) x) :
    Center.ChartFamily (field d A B κ δ ε ρ τ) l r
      (fun z => period d A B κ δ ε ρ τ (U z)) := by
  have hf (x : ℝ) (hx : x ∈ Ioo l r) := (hU x hx).2.orbit hA hB κ τ hε hρ
  choose! R hp hr hzero horbit using hf
  let q (z : ℝ) : Plane := (-√(1 + ε * z), 0)
  let S (z : ℝ) := range (Clock.clockwise (R z))
  have ho (x : ℝ) (hx : x ∈ Ioo l r) :
      OrbitAt (field d A B κ δ ε ρ τ) (q x) (period d A B κ δ ε ρ τ (U x)) (S x) := by
    simpa only [(hU x hx).1] using horbit x hx
  refine ⟨q, S, ?_, fun x hx => ⟨?_, hT x hx, ho x hx, ?_⟩⟩
  · intro x hx y hy he
    have h := Clock.radius_eq_of_range_eq (hr x hx 0) (hr y hy)
      (Clock.clockwise_periodic (hp y hy)) he
    rw [hzero x hx, hzero y hy, (hU x hx).1, (hU y hy).1] at h
    have hrad (z : ℝ) (hz : z ∈ Ioo l r) : 0 ≤ 1 + ε * z :=
      add_nonneg zero_le_one (mul_nonneg hε.le (hl.trans hz.1).le)
    exact mul_left_cancel₀ hε.ne' (add_left_cancel ((sqrt_inj (hrad x hx) (hrad y hy)).mp h))
  · simpa only [(hU x hx).1] using (hU x hx).2.transverse κ τ hε hρ
  · filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact ⟨S y, ho y hy⟩

end Periodic.PolarGraph
