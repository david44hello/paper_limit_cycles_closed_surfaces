-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SurfaceCycles.Defs
public import SurfaceCycles.Proofs.Sec2KleinAnalysis
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.PicardLindelof
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Section 2.1 Klein bottle ODE family, equivariance, and `C¹` return convergence

This module implements the explicit two-parameter real analytic vector field family
\eqref{eq:klein-family} on `T²` and its Klein bottle quotient `K = T² / J` (§2.1):
- `kleinD`, `kleinMVal`, `kleinTdot`, `kleinXdot` with `c = 1/2` (or general `0 < c < 1`),
  compact analytic parameter torus `(ε, a) = (sin α, sin β)`, joint real analyticity,
  `2π`-periodicity, and `J`-equivariance `J(t, x) = (t + π, -x)`.
- Angle variable `θ(t) = 2 * arctan (sin t / ρ)` satisfying `M = D / K(x - θ)`,
  `θ'(t) = 2ρ cos t / D`, and the angular ODE `dz/dt = a * (2ρ / D) * H_n(z, θ(t))`.
- Global ODE flow `kleinSol`, half-turn map `kleinQ`, full-turn return lift `kleinP`,
  and Klein half-return lift `kleinR = -kleinQ` satisfying `kleinR ∘ kleinR = kleinP`.
- Uniform `C¹` convergence `(kleinP a z - z) / a → 2 * ∫_{-π}^{π} H_n(z, u) du` as `a ↓ 0`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff Classical

namespace SurfaceCycles

/-! ## 1. Explicit formulas \eqref{eq:klein-family} and `J`-equivariance -/

/-- `D(ρ, t) = ρ² + sin² t` from §2.1. -/
noncomputable def kleinD (ρ t : ℝ) : ℝ := ρ ^ 2 + Real.sin t ^ 2

/-- `M(c, ρ, t, x) = (1 + c²) D - 2 c ((ρ² - sin² t) cos x + 2 ρ sin t sin x)` from §2.1. -/
noncomputable def kleinMVal (c ρ t x : ℝ) : ℝ :=
  (1 + c ^ 2) * kleinD ρ t -
    2 * c * ((ρ ^ 2 - Real.sin t ^ 2) * Real.cos x + 2 * ρ * Real.sin t * Real.sin x)

/-- First velocity component `dt/ds = D * M` of \eqref{eq:klein-family}. -/
noncomputable def kleinTdot (c ε a t x : ℝ) : ℝ :=
  kleinD (ε * a) t * kleinMVal c (ε * a) t x

/-- Second velocity component `dx/ds = 2 a cos t * M + 2 a ρ D * F(x)` of \eqref{eq:klein-family}. -/
noncomputable def kleinXdot (c ε a t x : ℝ) : ℝ :=
  2 * a * Real.cos t * kleinMVal c (ε * a) t x +
    2 * a * (ε * a) * kleinD (ε * a) t * kleinF x

lemma kleinD_pos {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) : 0 < kleinD ρ t := by
  unfold kleinD; positivity

lemma kleinD_shift_pi (ρ t : ℝ) : kleinD ρ (t + Real.pi) = kleinD ρ t := by
  simp [kleinD, Real.sin_add_pi]

lemma kleinD_periodic (ρ t : ℝ) : kleinD ρ (t + 2 * Real.pi) = kleinD ρ t := by
  simp [kleinD, Real.sin_add_two_pi]

lemma kleinMVal_J_inv (c ρ t x : ℝ) :
    kleinMVal c ρ (t + Real.pi) (-x) = kleinMVal c ρ t x := by
  unfold kleinMVal
  rw [kleinD_shift_pi, Real.sin_add_pi, Real.cos_neg, Real.sin_neg]
  ring

lemma kleinMVal_periodic_t (c ρ t x : ℝ) :
    kleinMVal c ρ (t + 2 * Real.pi) x = kleinMVal c ρ t x := by
  unfold kleinMVal
  rw [kleinD_periodic, Real.sin_add_two_pi]

lemma kleinMVal_periodic_x (c ρ t x : ℝ) :
    kleinMVal c ρ t (x + 2 * Real.pi) = kleinMVal c ρ t x := by
  unfold kleinMVal
  rw [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- `J`-equivariance of \eqref{eq:klein-family}: `dt/ds` is `J`-invariant and `dx/ds` changes sign. -/
theorem kleinTdot_J_inv (c ε a t x : ℝ) :
    kleinTdot c ε a (t + Real.pi) (-x) = kleinTdot c ε a t x := by
  unfold kleinTdot
  rw [kleinD_shift_pi, kleinMVal_J_inv]

theorem kleinXdot_J_anti (c ε a t x : ℝ) :
    kleinXdot c ε a (t + Real.pi) (-x) = -kleinXdot c ε a t x := by
  unfold kleinXdot
  rw [Real.cos_add_pi, kleinMVal_J_inv, kleinD_shift_pi, kleinF_odd]
  ring

theorem kleinTdot_periodic_t (c ε a t x : ℝ) :
    kleinTdot c ε a (t + 2 * Real.pi) x = kleinTdot c ε a t x := by
  unfold kleinTdot; rw [kleinD_periodic, kleinMVal_periodic_t]

theorem kleinTdot_periodic_x (c ε a t x : ℝ) :
    kleinTdot c ε a t (x + 2 * Real.pi) = kleinTdot c ε a t x := by
  unfold kleinTdot; rw [kleinMVal_periodic_x]

theorem kleinXdot_periodic_t (c ε a t x : ℝ) :
    kleinXdot c ε a (t + 2 * Real.pi) x = kleinXdot c ε a t x := by
  unfold kleinXdot; rw [Real.cos_add_two_pi, kleinMVal_periodic_t, kleinD_periodic]

theorem kleinXdot_periodic_x (c ε a t x : ℝ) :
    kleinXdot c ε a t (x + 2 * Real.pi) = kleinXdot c ε a t x := by
  unfold kleinXdot; rw [kleinMVal_periodic_x, kleinF_periodic]

/-! ## 2. Angle variable `θ(t) = 2 arctan (sin t / ρ)` and exact identities -/

/-- The angle function `θ(ρ, t) = 2 * arctan (sin t / ρ)` for `ρ > 0` (§2.1). -/
noncomputable def kleinTheta (ρ t : ℝ) : ℝ :=
  2 * Real.arctan (Real.sin t / ρ)

lemma kleinTheta_zero (ρ : ℝ) : kleinTheta ρ 0 = 0 := by simp [kleinTheta]

lemma kleinTheta_pi (ρ : ℝ) : kleinTheta ρ Real.pi = 0 := by simp [kleinTheta]

lemma kleinTheta_two_pi (ρ : ℝ) : kleinTheta ρ (2 * Real.pi) = 0 := by simp [kleinTheta]

lemma kleinTheta_shift_pi (ρ t : ℝ) : kleinTheta ρ (t + Real.pi) = -kleinTheta ρ t := by
  simp [kleinTheta, Real.sin_add_pi, neg_div]

lemma kleinTheta_periodic (ρ t : ℝ) : kleinTheta ρ (t + 2 * Real.pi) = kleinTheta ρ t := by
  simp [kleinTheta, Real.sin_add_two_pi]

lemma cos_kleinTheta {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) :
    Real.cos (kleinTheta ρ t) = (ρ ^ 2 - Real.sin t ^ 2) / kleinD ρ t := by
  unfold kleinTheta kleinD
  rw [Real.cos_two_mul, Real.cos_arctan]
  have hsq : (1 / Real.sqrt (1 + (Real.sin t / ρ) ^ 2)) ^ 2 = (1 + (Real.sin t / ρ) ^ 2)⁻¹ := by
    rw [one_div, inv_pow, Real.sq_sqrt (by positivity)]
  rw [hsq]
  have hpos : 0 < ρ ^ 2 + Real.sin t ^ 2 := by positivity
  have h1 : 1 + (Real.sin t / ρ) ^ 2 = (ρ ^ 2 + Real.sin t ^ 2) / ρ ^ 2 := by
    field_simp [ne_of_gt hρ]
  rw [h1, inv_div]
  field_simp [ne_of_gt hpos]
  ring

lemma sin_kleinTheta {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) :
    Real.sin (kleinTheta ρ t) = (2 * ρ * Real.sin t) / kleinD ρ t := by
  unfold kleinTheta kleinD
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have hsq : (Real.sqrt (1 + (Real.sin t / ρ) ^ 2)) ^ 2 = 1 + (Real.sin t / ρ) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hpos : 0 < ρ ^ 2 + Real.sin t ^ 2 := by positivity
  have h1 : 1 + (Real.sin t / ρ) ^ 2 = (ρ ^ 2 + Real.sin t ^ 2) / ρ ^ 2 := by
    field_simp [ne_of_gt hρ]
  have hmul : (Real.sin t / ρ) / Real.sqrt (1 + (Real.sin t / ρ) ^ 2) *
      (1 / Real.sqrt (1 + (Real.sin t / ρ) ^ 2)) =
      (Real.sin t / ρ) / (1 + (Real.sin t / ρ) ^ 2) := by
    rw [div_mul_div_comm, mul_one, ← sq, hsq]
  rw [mul_assoc, hmul, h1]
  field_simp [ne_of_gt hρ, ne_of_gt hpos]

/-- Exact identity `M = D / K(x - θ(t))` (§2.1). -/
theorem kleinMVal_eq_D_div_K {c ρ : ℝ} (hρ : 0 < ρ) (t x : ℝ) :
    kleinMVal c ρ t x = kleinD ρ t / kleinK c (x - kleinTheta ρ t) := by
  unfold kleinMVal kleinK
  rw [div_inv_eq_mul, Real.cos_sub, cos_kleinTheta hρ t, sin_kleinTheta hρ t]
  have hDne : kleinD ρ t ≠ 0 := ne_of_gt (kleinD_pos hρ t)
  field_simp [hDne]

theorem kleinMVal_pos {c ρ : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hρ : 0 < ρ) (t x : ℝ) :
    0 < kleinMVal c ρ t x := by
  rw [kleinMVal_eq_D_div_K hρ t x]
  exact div_pos (kleinD_pos hρ t) (kleinK_pos hc0 hc1 _)

theorem kleinTdot_pos {c ε a : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hε : 0 < ε) (ha : 0 < a) (t x : ℝ) :
    0 < kleinTdot c ε a t x :=
  mul_pos (kleinD_pos (mul_pos hε ha) t) (kleinMVal_pos hc0 hc1 (mul_pos hε ha) t x)

/-- Exact derivative `θ'(t) = 2 ρ cos t / D(ρ, t)` (§2.1). -/
theorem kleinTheta_hasDerivAt {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) :
    HasDerivAt (kleinTheta ρ) (2 * ρ * Real.cos t / kleinD ρ t) t := by
  unfold kleinTheta kleinD
  have h1 : HasDerivAt (fun s => Real.sin s / ρ) (Real.cos t / ρ) t :=
    (Real.hasDerivAt_sin t).div_const ρ
  have h2 : HasDerivAt (fun s => Real.arctan (Real.sin s / ρ))
      ((1 + (Real.sin t / ρ) ^ 2)⁻¹ * (Real.cos t / ρ)) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_arctan (Real.sin t / ρ)).comp t h1
  have h3 := h2.const_mul 2
  convert h3 using 1
  have hpos : 0 < ρ ^ 2 + Real.sin t ^ 2 := by positivity
  field_simp [ne_of_gt hρ, ne_of_gt hpos]

/-- Exact angular reduction identity \eqref{eq:klein-angular}:
with `N = q_n + 1`, `ε = 1 / N`, `ρ = ε * a = a / N`, and `z = x - N * θ(t)`,
`kleinXdot / kleinTdot - N * θ'(t) = a * (2ρ / D) * kleinH c n₀ z (θ t)`. -/
theorem klein_angular_rhs_eq {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (n₀ : ℕ)
    {a : ℝ} (ha : 0 < a) (t z : ℝ) :
    let N : ℝ := ((kleinPrime n₀ + 1 : ℕ) : ℝ)
    let ε : ℝ := N⁻¹
    let ρ : ℝ := ε * a
    let x : ℝ := z + N * kleinTheta ρ t
    kleinXdot c ε a t x / kleinTdot c ε a t x - N * (2 * ρ * Real.cos t / kleinD ρ t) =
      a * (2 * ρ / kleinD ρ t) * kleinH c n₀ z (kleinTheta ρ t) := by
  intro N ε ρ x
  have hN_pos : 0 < N := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hε_pos : 0 < ε := inv_pos.mpr hN_pos
  have hρ_pos : 0 < ρ := mul_pos hε_pos ha
  have hD_ne : kleinD ρ t ≠ 0 := ne_of_gt (kleinD_pos hρ_pos t)
  have hM_ne : kleinMVal c ρ t x ≠ 0 := ne_of_gt (kleinMVal_pos hc0 hc1 hρ_pos t x)
  have hNρ : N * ρ = a := by dsimp only [ρ, ε]; field_simp [ne_of_gt hN_pos]
  have hx_sub : x - kleinTheta ρ t = z + (kleinPrime n₀ : ℝ) * kleinTheta ρ t := by
    dsimp only [x, N]; push_cast; ring
  have hM_eq : kleinMVal c ρ t x = kleinD ρ t / kleinK c (z + (kleinPrime n₀ : ℝ) * kleinTheta ρ t) := by
    rw [kleinMVal_eq_D_div_K hρ_pos t x, hx_sub]
  unfold kleinXdot kleinTdot kleinH
  have hK_ne : kleinK c (z + (kleinPrime n₀ : ℝ) * kleinTheta ρ t) ≠ 0 :=
    ne_of_gt (kleinK_pos hc0 hc1 _)
  have hstep : (2 * a * Real.cos t * kleinMVal c ρ t x + 2 * a * ρ * kleinD ρ t * kleinF x) /
      (kleinD ρ t * kleinMVal c ρ t x) - N * (2 * ρ * Real.cos t / kleinD ρ t) =
      2 * a * ρ * kleinF x / kleinMVal c ρ t x := by
    have h1 : a * (Real.cos t * kleinMVal c ρ t x) = N * ρ * (Real.cos t * kleinMVal c ρ t x) := by
      rw [hNρ]
    field_simp [hD_ne, hM_ne]
    nlinarith [h1]
  rw [hstep, hM_eq]
  field_simp [hD_ne, hK_ne]
  have hx_eq : x = z + ((kleinPrime n₀ + 1 : ℕ) : ℝ) * kleinTheta ρ t := rfl
  rw [hx_eq]
  ring_nf

/-- Parity of `kleinH`: `H(-z, -u) = -H(z, u)` (driving `J`-equivariance of the angular ODE!). -/
lemma kleinH_neg (c : ℝ) (n₀ : ℕ) (z u : ℝ) :
    kleinH c n₀ (-z) (-u) = -kleinH c n₀ z u := by
  unfold kleinH
  have h1 : -z + ((kleinPrime n₀ + 1 : ℕ) : ℝ) * -u = -(z + ((kleinPrime n₀ + 1 : ℕ) : ℝ) * u) := by ring
  have h2 : -z + (kleinPrime n₀ : ℝ) * -u = -(z + (kleinPrime n₀ : ℝ) * u) := by ring
  rw [h1, h2, kleinF_odd, kleinK_even]
  ring

lemma kleinH_periodic_z (c : ℝ) (n₀ : ℕ) (z u : ℝ) :
    kleinH c n₀ (z + 2 * Real.pi) u = kleinH c n₀ z u := by
  unfold kleinH
  have h1 : z + 2 * Real.pi + ((kleinPrime n₀ + 1 : ℕ) : ℝ) * u =
      (z + ((kleinPrime n₀ + 1 : ℕ) : ℝ) * u) + 2 * Real.pi := by ring
  have h2 : z + 2 * Real.pi + (kleinPrime n₀ : ℝ) * u =
      (z + (kleinPrime n₀ : ℝ) * u) + 2 * Real.pi := by ring
  rw [h1, h2, kleinF_periodic, kleinK_periodic]

/-! ## 3. Exact weight mass bound `∫_0^{2π} (2ρ / D) dt ≤ 4π` -/

/-- Exact antiderivative of `2ρ / (ρ² + sin² t)` on `(-π/2, π/2)`:
`t ↦ (2 / √(1 + ρ²)) * arctan (√(1 + ρ²) * tan t / ρ)`! -/
lemma integral_weight_half_turn {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ t in (-Real.pi / 2)..(Real.pi / 2), (2 * ρ / kleinD ρ t) ≤ 2 * Real.pi := by
  -- Use the direct substitution `t ↦ (2 / √(1 + ρ²)) * arctan (√(1 + ρ²) * tan t / ρ)` on
  -- `[-π/2 + η, π/2 - η]` for `η → 0⁺`, since `2 * ρ / kleinD ρ t ≥ 0` is continuous on `[-π/2, π/2]`!
  set S := Real.sqrt (1 + ρ ^ 2)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hS_ge1 : 1 ≤ S := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith
  have hS_sq : S ^ 2 = 1 + ρ ^ 2 := Real.sq_sqrt (by positivity)
  let G : ℝ → ℝ := fun t => (2 / S) * Real.arctan (S * Real.tan t / ρ)
  have hG_deriv : ∀ t ∈ Ioo (-Real.pi / 2) (Real.pi / 2),
      HasDerivAt G (2 * ρ / kleinD ρ t) t := by
    intro t ht
    have hcos_pos : 0 < Real.cos t := by
      apply Real.cos_pos_of_mem_Ioo
      exact ⟨by linarith [ht.1], ht.2⟩
    have hcos_ne : Real.cos t ≠ 0 := ne_of_gt hcos_pos
    have htan : HasDerivAt Real.tan (1 / Real.cos t ^ 2) t := Real.hasDerivAt_tan hcos_ne
    have harg : HasDerivAt (fun s => S * Real.tan s / ρ) ((S / ρ) * (1 / Real.cos t ^ 2)) t := by
      have h := (htan.const_mul S).div_const ρ
      convert h using 1; ring
    have harc : HasDerivAt (fun s => Real.arctan (S * Real.tan s / ρ))
        ((1 + (S * Real.tan t / ρ) ^ 2)⁻¹ * ((S / ρ) * (1 / Real.cos t ^ 2))) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_arctan (S * Real.tan t / ρ)).comp t harg
    have hG := harc.const_mul (2 / S)
    convert hG using 1
    unfold kleinD
    have hsc := Real.sin_sq_add_cos_sq t
    have htan_eq : Real.tan t = Real.sin t / Real.cos t := Real.tan_eq_sin_div_cos t
    rw [htan_eq]
    have hden1 : 1 + (S * (Real.sin t / Real.cos t) / ρ) ^ 2 =
        (ρ ^ 2 + Real.sin t ^ 2) / (ρ ^ 2 * Real.cos t ^ 2) := by
      field_simp [ne_of_gt hρ, hcos_ne]
      nlinarith [hS_sq, hsc]
    rw [hden1]
    have hDpos : 0 < ρ ^ 2 + Real.sin t ^ 2 := by positivity
    field_simp [ne_of_gt hS_pos, ne_of_gt hρ, hcos_ne, ne_of_gt hDpos]
  -- For every `0 < η < π / 2`, `∫_{-π/2 + η}^{π/2 - η} (2ρ / D) = G(π/2 - η) - G(-π/2 + η) ≤ 2π / S ≤ 2π`:
  have hsub_le : ∀ η : ℝ, 0 < η → η < Real.pi / 2 →
      ∫ t in (-Real.pi / 2 + η)..(Real.pi / 2 - η), (2 * ρ / kleinD ρ t) ≤ 2 * Real.pi := by
    intro η hη0 hη1
    have hle : -Real.pi / 2 + η ≤ Real.pi / 2 - η := by linarith
    have hd : ∀ t ∈ Set.uIcc (-Real.pi / 2 + η) (Real.pi / 2 - η),
        HasDerivAt G (2 * ρ / kleinD ρ t) t := by
      intro t ht
      rw [Set.uIcc_of_le hle] at ht
      exact hG_deriv t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hcont : Continuous (fun t => 2 * ρ / kleinD ρ t) :=
      continuous_const.div (continuous_const.add (Real.continuous_sin.pow 2))
        (fun t => ne_of_gt (kleinD_pos hρ t))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
    have ha1 : Real.arctan (S * Real.tan (Real.pi / 2 - η) / ρ) ≤ Real.pi / 2 :=
      le_of_lt (Real.arctan_lt_pi_div_two _)
    have ha2 : -(Real.pi / 2) ≤ Real.arctan (S * Real.tan (-Real.pi / 2 + η) / ρ) :=
      le_of_lt (Real.neg_pi_div_two_lt_arctan _)
    have hS_inv : 2 / S ≤ 2 := by rw [div_le_iff₀ hS_pos]; linarith
    dsimp only [G]
    have hdiff : Real.arctan (S * Real.tan (Real.pi / 2 - η) / ρ) -
        Real.arctan (S * Real.tan (-Real.pi / 2 + η) / ρ) ≤ Real.pi := by linarith
    have hnonneg : 0 ≤ 2 / S := by positivity
    calc (2 / S) * Real.arctan (S * Real.tan (Real.pi / 2 - η) / ρ) -
          (2 / S) * Real.arctan (S * Real.tan (-Real.pi / 2 + η) / ρ)
        = (2 / S) * (Real.arctan (S * Real.tan (Real.pi / 2 - η) / ρ) -
            Real.arctan (S * Real.tan (-Real.pi / 2 + η) / ρ)) := by ring
      _ ≤ (2 / S) * Real.pi := mul_le_mul_of_nonneg_left hdiff hnonneg
      _ ≤ 2 * Real.pi := mul_le_mul_of_nonneg_right hS_inv (le_of_lt Real.pi_pos)
  -- Take `η → 0⁺` by continuity of `η ↦ ∫_{-π/2 + η}^{π/2 - η} (2ρ / D)`:
  have hcont_f : Continuous (fun t => 2 * ρ / kleinD ρ t) :=
    continuous_const.div (continuous_const.add (Real.continuous_sin.pow 2))
      (fun t => ne_of_gt (kleinD_pos hρ t))
  have hlim : Tendsto (fun η : ℝ => ∫ t in (-Real.pi / 2 + η)..(Real.pi / 2 - η), (2 * ρ / kleinD ρ t))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in (-Real.pi / 2)..(Real.pi / 2), (2 * ρ / kleinD ρ t))) := by
    have h1 : Tendsto (fun η : ℝ => ∫ t in (0 : ℝ)..(Real.pi / 2 - η), (2 * ρ / kleinD ρ t))
        (𝓝 (0 : ℝ)) (𝓝 (∫ t in (0 : ℝ)..(Real.pi / 2), (2 * ρ / kleinD ρ t))) := by
      have hc := (intervalIntegral.continuous_primitive
        (fun a b => hcont_f.intervalIntegrable (μ := MeasureTheory.volume) a b) 0).continuousAt
        (x := Real.pi / 2)
      have harg : Tendsto (fun η : ℝ => Real.pi / 2 - η) (𝓝 (0 : ℝ)) (𝓝 (Real.pi / 2)) := by
        simpa [sub_zero] using (tendsto_const_nhds (x := Real.pi / 2)).sub (tendsto_id (x := 𝓝 (0 : ℝ)))
      exact hc.tendsto.comp harg
    have h2 : Tendsto (fun η : ℝ => ∫ t in (0 : ℝ)..(-Real.pi / 2 + η), (2 * ρ / kleinD ρ t))
        (𝓝 (0 : ℝ)) (𝓝 (∫ t in (0 : ℝ)..(-Real.pi / 2), (2 * ρ / kleinD ρ t))) := by
      have hc := (intervalIntegral.continuous_primitive
        (fun a b => hcont_f.intervalIntegrable (μ := MeasureTheory.volume) a b) 0).continuousAt
        (x := -Real.pi / 2)
      have harg : Tendsto (fun η : ℝ => -Real.pi / 2 + η) (𝓝 (0 : ℝ)) (𝓝 (-Real.pi / 2)) := by
        simpa [add_zero] using (tendsto_const_nhds (x := -Real.pi / 2)).add (tendsto_id (x := 𝓝 (0 : ℝ)))
      exact hc.tendsto.comp harg
    have hsub_t : Tendsto (fun η : ℝ => (∫ t in (0 : ℝ)..(Real.pi / 2 - η), (2 * ρ / kleinD ρ t)) -
        ∫ t in (0 : ℝ)..(-Real.pi / 2 + η), (2 * ρ / kleinD ρ t))
        (𝓝[>] (0 : ℝ))
        (𝓝 ((∫ t in (0 : ℝ)..(Real.pi / 2), (2 * ρ / kleinD ρ t)) -
          ∫ t in (0 : ℝ)..(-Real.pi / 2), (2 * ρ / kleinD ρ t))) :=
      (h1.sub h2).mono_left nhdsWithin_le_nhds
    have hrew : ∀ a b : ℝ, (∫ t in (0 : ℝ)..b, (2 * ρ / kleinD ρ t)) -
        (∫ t in (0 : ℝ)..a, (2 * ρ / kleinD ρ t)) = ∫ t in a..b, (2 * ρ / kleinD ρ t) := by
      intro a b
      rw [sub_eq_iff_eq_add, add_comm, intervalIntegral.integral_add_adjacent_intervals
        (hcont_f.intervalIntegrable (μ := MeasureTheory.volume) _ _)
        (hcont_f.intervalIntegrable (μ := MeasureTheory.volume) _ _)]
    simp_rw [hrew] at hsub_t
    exact hsub_t
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (half_pos Real.pi_pos)] with η hη
  exact hsub_le η hη.1 hη.2

/-- Total weight mass over any full turn `[0, 2π]` is at most `4π` (§2.1). -/
theorem integral_weight_full_turn {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), (2 * ρ / kleinD ρ t) ≤ 4 * Real.pi := by
  have hcont : Continuous (fun t => 2 * ρ / kleinD ρ t) :=
    continuous_const.div (continuous_const.add (Real.continuous_sin.pow 2))
      (fun t => ne_of_gt (kleinD_pos hρ t))
  have hhalf1 : ∫ t in (0 : ℝ)..Real.pi, (2 * ρ / kleinD ρ t) =
      ∫ t in (-Real.pi / 2)..(Real.pi / 2), (2 * ρ / kleinD ρ t) := by
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) (-Real.pi / 2) 0)
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 (Real.pi / 2))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 (Real.pi / 2))
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) (Real.pi / 2) Real.pi)
    have hshift : ∫ t in (Real.pi / 2)..Real.pi, (2 * ρ / kleinD ρ t) =
        ∫ t in (-Real.pi / 2)..(0 : ℝ), (2 * ρ / kleinD ρ t) := by
      have h := intervalIntegral.integral_comp_add_right (fun t => 2 * ρ / kleinD ρ t) Real.pi
        (a := -Real.pi / 2) (b := 0)
      have ha : -Real.pi / 2 + Real.pi = Real.pi / 2 := by ring
      have hb : (0 : ℝ) + Real.pi = Real.pi := zero_add _
      rw [ha, hb] at h
      simp_rw [kleinD_shift_pi] at h
      exact h.symm
    linarith
  have hhalf2 : ∫ t in Real.pi..(2 * Real.pi), (2 * ρ / kleinD ρ t) =
      ∫ t in (0 : ℝ)..Real.pi, (2 * ρ / kleinD ρ t) := by
    have h := intervalIntegral.integral_comp_add_right (fun t => 2 * ρ / kleinD ρ t) Real.pi
      (a := 0) (b := Real.pi)
    have ha : (0 : ℝ) + Real.pi = Real.pi := zero_add _
    have hb : Real.pi + Real.pi = 2 * Real.pi := by ring
    rw [ha, hb] at h
    simp_rw [kleinD_shift_pi] at h
    exact h.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 Real.pi)
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) Real.pi (2 * Real.pi)),
    hhalf2, hhalf1]
  linarith [integral_weight_half_turn hρ]

/-! ## 4. Explicit `O(ρ)` resonance integral convergence (§2.1) -/

/-- Exact trigonometric bound `2ρ(1 - cos t) / D(ρ, t) ≤ 2ρ` on `[-π/2, π/2]`. -/
lemma klein_weight_sub_thetaDeriv_le {ρ : ℝ} (hρ : 0 < ρ) {t : ℝ}
    (ht : t ∈ Icc (-Real.pi / 2) (Real.pi / 2)) :
    0 ≤ 2 * ρ / kleinD ρ t - 2 * ρ * Real.cos t / kleinD ρ t ∧
    2 * ρ / kleinD ρ t - 2 * ρ * Real.cos t / kleinD ρ t ≤ 2 * ρ := by
  have hcos_nn : 0 ≤ Real.cos t :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1], ht.2⟩
  have hcos_le : Real.cos t ≤ 1 := Real.cos_le_one t
  have hDpos : 0 < kleinD ρ t := kleinD_pos hρ t
  have hnum_eq : 2 * ρ / kleinD ρ t - 2 * ρ * Real.cos t / kleinD ρ t =
      2 * ρ * (1 - Real.cos t) / kleinD ρ t := by ring
  rw [hnum_eq]
  constructor
  · exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (le_of_lt hDpos)
  · rw [div_le_iff₀ hDpos]
    have hsc := Real.sin_sq_add_cos_sq t
    have hD_ge : 1 - Real.cos t ≤ kleinD ρ t := by
      unfold kleinD
      nlinarith [sq_nonneg ρ, hcos_nn, hcos_le, hsc]
    nlinarith [hρ]

/-- Exact substitution + `O(ρ)` bound on `[-π/2, π/2]`:
`|∫_{-π/2}^{π/2} (2ρ/D(ρ,t)) ψ(θ(ρ,t)) dt - ∫_{-π}^{π} ψ(u) du| ≤ (4 + 2π) ρ M`. -/
lemma integral_weight_comp_half_turn {ρ M : ℝ} (hρ : 0 < ρ) (hM : 0 ≤ M)
    {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ_bound : ∀ u, |ψ u| ≤ M) :
    |(∫ t in (-Real.pi / 2)..(Real.pi / 2), (2 * ρ / kleinD ρ t) * ψ (kleinTheta ρ t)) -
      ∫ u in (-Real.pi)..Real.pi, ψ u| ≤ (4 + 2 * Real.pi) * ρ * M := by
  have hD_cont : Continuous (fun t => 2 * ρ / kleinD ρ t) :=
    continuous_const.div (continuous_const.add (Real.continuous_sin.pow 2))
      (fun t => ne_of_gt (kleinD_pos hρ t))
  have hθ_cont : Continuous (kleinTheta ρ) := by
    unfold kleinTheta
    exact continuous_const.mul (Real.continuous_arctan.comp (Real.continuous_sin.div_const ρ))
  have hθ'_cont : Continuous (fun t => 2 * ρ * Real.cos t / kleinD ρ t) :=
    (continuous_const.mul Real.continuous_cos).div
      (continuous_const.add (Real.continuous_sin.pow 2))
      (fun t => ne_of_gt (kleinD_pos hρ t))
  -- Exact substitution: `∫_{-π/2}^{π/2} θ'(t) ψ(θ(t)) dt = ∫_{θ(-π/2)}^{θ(π/2)} ψ(u) du`.
  have hsub : (∫ t in (-Real.pi / 2)..(Real.pi / 2),
      (2 * ρ * Real.cos t / kleinD ρ t) * ψ (kleinTheta ρ t)) =
      ∫ u in (kleinTheta ρ (-Real.pi / 2))..(kleinTheta ρ (Real.pi / 2)), ψ u := by
    have h1 := intervalIntegral.integral_comp_mul_deriv
      (a := -Real.pi / 2) (b := Real.pi / 2)
      (f := kleinTheta ρ) (f' := fun t => 2 * ρ * Real.cos t / kleinD ρ t) (g := ψ)
      (fun t _ => kleinTheta_hasDerivAt hρ t) hθ'_cont.continuousOn hψ_cont
    simpa [mul_comm] using h1
  -- Bound the remainder `∫_{-π/2}^{π/2} (2ρ/D - θ') ψ(θ) dt` by `2π ρ M`.
  have hrem_le : |(∫ t in (-Real.pi / 2)..(Real.pi / 2),
      (2 * ρ / kleinD ρ t) * ψ (kleinTheta ρ t)) -
      ∫ t in (-Real.pi / 2)..(Real.pi / 2),
        (2 * ρ * Real.cos t / kleinD ρ t) * ψ (kleinTheta ρ t)| ≤ 2 * Real.pi * ρ * M := by
    have hsub_int := intervalIntegral.integral_sub
      (f := fun t => (2 * ρ / kleinD ρ t) * ψ (kleinTheta ρ t))
      (g := fun t => (2 * ρ * Real.cos t / kleinD ρ t) * ψ (kleinTheta ρ t))
      (a := -Real.pi / 2) (b := Real.pi / 2)
      ((hD_cont.mul (hψ_cont.comp hθ_cont)).intervalIntegrable (μ := MeasureTheory.volume) _ _)
      ((hθ'_cont.mul (hψ_cont.comp hθ_cont)).intervalIntegrable (μ := MeasureTheory.volume) _ _)
    rw [← hsub_int]
    have hle : (-Real.pi / 2 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
    calc |∫ t in (-Real.pi / 2)..(Real.pi / 2),
            ((2 * ρ / kleinD ρ t) * ψ (kleinTheta ρ t) -
             (2 * ρ * Real.cos t / kleinD ρ t) * ψ (kleinTheta ρ t))|
        ≤ ∫ t in (-Real.pi / 2)..(Real.pi / 2),
            |(2 * ρ / kleinD ρ t) * ψ (kleinTheta ρ t) -
             (2 * ρ * Real.cos t / kleinD ρ t) * ψ (kleinTheta ρ t)| :=
          intervalIntegral.abs_integral_le_integral_abs hle
      _ ≤ ∫ _ in (-Real.pi / 2)..(Real.pi / 2), (2 * ρ * M) := by
          refine intervalIntegral.integral_mono_on hle ?_ (intervalIntegrable_const) ?_
          · exact (((hD_cont.mul (hψ_cont.comp hθ_cont)).sub
              (hθ'_cont.mul (hψ_cont.comp hθ_cont))).abs).intervalIntegrable
              (μ := MeasureTheory.volume) _ _
          · intro t ht
            rw [← sub_mul, abs_mul]
            have hb := klein_weight_sub_thetaDeriv_le hρ ht
            rw [abs_of_nonneg hb.1]
            exact mul_le_mul hb.2 (hψ_bound _) (abs_nonneg _) (by positivity)
      _ = 2 * Real.pi * ρ * M := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  -- Bound the tail `∫_{-π}^{π} ψ - ∫_{-α}^{α} ψ` where `α = θ(π/2) = 2 arctan(1/ρ) ∈ (0, π)`.
  set α := kleinTheta ρ (Real.pi / 2)
  have hα_eq : α = 2 * Real.arctan (1 / ρ) := by
    dsimp only [α, kleinTheta]; rw [Real.sin_pi_div_two]
  have hα_neg : kleinTheta ρ (-Real.pi / 2) = -α := by
    dsimp only [α, kleinTheta]
    rw [show (-Real.pi / 2 : ℝ) = -(Real.pi / 2) by ring, Real.sin_neg, Real.sin_pi_div_two,
      neg_div, Real.arctan_neg]; ring
  have hα_lt_pi : α < Real.pi := by
    rw [hα_eq]; linarith [Real.arctan_lt_pi_div_two (1 / ρ)]
  have hα_pos : 0 < α := by
    rw [hα_eq]; have : 0 < Real.arctan (1 / ρ) := Real.arctan_pos.mpr (by positivity); linarith
  -- Exact identity `π/2 - arctan(1/ρ) = arctan(ρ) ≤ ρ`!
  have hpi_sub_α : Real.pi - α ≤ 2 * ρ := by
    rw [hα_eq]
    have hinv : Real.arctan (1 / ρ) + Real.arctan ρ = Real.pi / 2 := by
      have h := Real.arctan_inv_of_pos hρ
      rw [one_div]; linarith
    have harctan_le : Real.arctan ρ ≤ ρ := by
      -- Mean value theorem on `[0, ρ]` since `deriv arctan t = 1/(1+t²) ≤ 1`!
      have hderiv : ∀ t : ℝ, HasDerivAt (fun x => x - Real.arctan x) (1 - 1 / (1 + t ^ 2)) t :=
        fun t => (hasDerivAt_id t).sub (Real.hasDerivAt_arctan t)
      have hmono : MonotoneOn (fun x => x - Real.arctan x) (Icc (0 : ℝ) ρ) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 ρ)
        · exact (continuous_id.sub Real.continuous_arctan).continuousOn
        · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
        · intro t _
          rw [(hderiv t).deriv]
          have h1 : (1 : ℝ) ≤ 1 + t ^ 2 := by nlinarith
          have h2 : 1 / (1 + t ^ 2) ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
          linarith
      have h0 := hmono ⟨le_rfl, le_of_lt hρ⟩ ⟨le_of_lt hρ, le_rfl⟩ (le_of_lt hρ)
      simp only [Real.arctan_zero, sub_zero] at h0
      linarith
    linarith
  have htail_le : |(∫ u in (-α)..α, ψ u) - ∫ u in (-Real.pi)..Real.pi, ψ u| ≤ 4 * ρ * M := by
    have hsplit : ∫ u in (-Real.pi)..Real.pi, ψ u =
        (∫ u in (-Real.pi)..(-α), ψ u) + (∫ u in (-α)..α, ψ u) + (∫ u in α..Real.pi, ψ u) := by
      rw [intervalIntegral.integral_add_adjacent_intervals
          (hψ_cont.intervalIntegrable (μ := MeasureTheory.volume) _ _)
          (hψ_cont.intervalIntegrable (μ := MeasureTheory.volume) _ _),
        intervalIntegral.integral_add_adjacent_intervals
          (hψ_cont.intervalIntegrable (μ := MeasureTheory.volume) _ _)
          (hψ_cont.intervalIntegrable (μ := MeasureTheory.volume) _ _)]
    rw [hsplit]
    have hdiff_eq : (∫ u in (-α)..α, ψ u) -
        ((∫ u in (-Real.pi)..(-α), ψ u) + (∫ u in (-α)..α, ψ u) + (∫ u in α..Real.pi, ψ u)) =
        -(∫ u in (-Real.pi)..(-α), ψ u) - ∫ u in α..Real.pi, ψ u := by ring
    rw [hdiff_eq]
    have hleft : |∫ u in (-Real.pi)..(-α), ψ u| ≤ (Real.pi - α) * M := by
      calc |∫ u in (-Real.pi)..(-α), ψ u|
          ≤ ∫ u in (-Real.pi)..(-α), |ψ u| :=
            intervalIntegral.abs_integral_le_integral_abs (by linarith)
        _ ≤ ∫ _ in (-Real.pi)..(-α), M :=
            intervalIntegral.integral_mono_on (by linarith)
              (hψ_cont.abs.intervalIntegrable (μ := MeasureTheory.volume) _ _)
              intervalIntegrable_const (fun u _ => hψ_bound u)
        _ = (Real.pi - α) * M := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hright : |∫ u in α..Real.pi, ψ u| ≤ (Real.pi - α) * M := by
      calc |∫ u in α..Real.pi, ψ u|
          ≤ ∫ u in α..Real.pi, |ψ u| :=
            intervalIntegral.abs_integral_le_integral_abs (by linarith)
        _ ≤ ∫ _ in α..Real.pi, M :=
            intervalIntegral.integral_mono_on (by linarith)
              (hψ_cont.abs.intervalIntegrable (μ := MeasureTheory.volume) _ _)
              intervalIntegrable_const (fun u _ => hψ_bound u)
        _ = (Real.pi - α) * M := by rw [intervalIntegral.integral_const, smul_eq_mul]
    have htri : |-(∫ u in (-Real.pi)..(-α), ψ u) - ∫ u in α..Real.pi, ψ u| ≤
        |∫ u in (-Real.pi)..(-α), ψ u| + |∫ u in α..Real.pi, ψ u| := by
      have := abs_add_le (-(∫ u in (-Real.pi)..(-α), ψ u)) (-(∫ u in α..Real.pi, ψ u))
      rw [abs_neg, abs_neg] at this
      simpa [sub_eq_add_neg] using this
    nlinarith [hpi_sub_α, hM]
  rw [hα_neg] at hsub
  have htri := abs_add_le
    ((∫ t in (-Real.pi / 2)..(Real.pi / 2), (2 * ρ / kleinD ρ t) * ψ (kleinTheta ρ t)) -
      ∫ t in (-Real.pi / 2)..(Real.pi / 2), (2 * ρ * Real.cos t / kleinD ρ t) * ψ (kleinTheta ρ t))
    ((∫ u in (-α)..α, ψ u) - ∫ u in (-Real.pi)..Real.pi, ψ u)
  rw [hsub] at htri hrem_le
  have hsimp : ((∫ t in (-Real.pi / 2)..(Real.pi / 2), (2 * ρ / kleinD ρ t) * ψ (kleinTheta ρ t)) -
      ∫ u in (-α)..α, ψ u) + ((∫ u in (-α)..α, ψ u) - ∫ u in (-Real.pi)..Real.pi, ψ u) =
      (∫ t in (-Real.pi / 2)..(Real.pi / 2), (2 * ρ / kleinD ρ t) * ψ (kleinTheta ρ t)) -
        ∫ u in (-Real.pi)..Real.pi, ψ u := by ring
  rw [hsimp] at htri
  linarith

/-- Full-turn resonance integral convergence with explicit `O(ρ)` rate (§2.1):
`|∫_0^{2π} (2ρ/D(ρ,t)) ψ(θ(ρ,t)) dt - 2 ∫_{-π}^{π} ψ(u) du| ≤ (8 + 4π) ρ M`. -/
theorem integral_weight_comp_full_turn {ρ M : ℝ} (hρ : 0 < ρ) (hM : 0 ≤ M)
    {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ_bound : ∀ u, |ψ u| ≤ M) :
    |(∫ t in (0 : ℝ)..(2 * Real.pi), (2 * ρ / kleinD ρ t) * ψ (kleinTheta ρ t)) -
      2 * ∫ u in (-Real.pi)..Real.pi, ψ u| ≤ (8 + 4 * Real.pi) * ρ * M := by
  let g : ℝ → ℝ := fun t => (2 * ρ / kleinD ρ t) * ψ (kleinTheta ρ t)
  have hg_cont : Continuous g :=
    (continuous_const.div (continuous_const.add (Real.continuous_sin.pow 2))
      (fun t => ne_of_gt (kleinD_pos hρ t))).mul
      (hψ_cont.comp (continuous_const.mul (Real.continuous_arctan.comp (Real.continuous_sin.div_const ρ))))
  have hg_per : ∀ t, g (t + 2 * Real.pi) = g t := fun t => by
    dsimp only [g, kleinD, kleinTheta]; rw [Real.sin_add_two_pi]
  -- By `2π`-periodicity, `∫_0^{2π} g = ∫_{-π/2}^{π/2} g + ∫_{π/2}^{3π/2} g`:
  have hsplit : ∫ t in (0 : ℝ)..(2 * Real.pi), g t =
      (∫ t in (-Real.pi / 2)..(Real.pi / 2), g t) + ∫ t in (Real.pi / 2)..(3 * Real.pi / 2), g t := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) (-Real.pi / 2) 0)
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 (Real.pi / 2))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 (Real.pi / 2))
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) (Real.pi / 2) (3 * Real.pi / 2))
    have h3 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 (3 * Real.pi / 2))
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) (3 * Real.pi / 2) (2 * Real.pi))
    have hshift : ∫ t in (3 * Real.pi / 2)..(2 * Real.pi), g t = ∫ t in (-Real.pi / 2)..(0 : ℝ), g t := by
      have h := intervalIntegral.integral_comp_add_right g (2 * Real.pi)
        (a := -Real.pi / 2) (b := 0)
      have ha : -Real.pi / 2 + 2 * Real.pi = 3 * Real.pi / 2 := by ring
      have hb : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := zero_add _
      rw [ha, hb] at h
      simp_rw [hg_per] at h
      exact h.symm
    linarith
  -- Second half-turn `∫_{π/2}^{3π/2} g(t) dt = ∫_{-π/2}^{π/2} (2ρ/D(ρ,s)) ψ(-θ(ρ,s)) ds`:
  have hsecond : ∫ t in (Real.pi / 2)..(3 * Real.pi / 2), g t =
      ∫ s in (-Real.pi / 2)..(Real.pi / 2), (2 * ρ / kleinD ρ s) * ψ (-kleinTheta ρ s) := by
    have h := intervalIntegral.integral_comp_add_right g Real.pi
      (a := -Real.pi / 2) (b := Real.pi / 2)
    have ha : -Real.pi / 2 + Real.pi = Real.pi / 2 := by ring
    have hb : Real.pi / 2 + Real.pi = 3 * Real.pi / 2 := by ring
    rw [ha, hb] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun s _ => ?_
    dsimp only [g]
    rw [kleinD_shift_pi, kleinTheta_shift_pi]
  have hneg_int : ∫ u in (-Real.pi)..Real.pi, ψ (-u) = ∫ u in (-Real.pi)..Real.pi, ψ u := by
    simp [intervalIntegral.integral_comp_neg]
  have hb1 := integral_weight_comp_half_turn hρ hM hψ_cont hψ_bound
  have hb2 := integral_weight_comp_half_turn hρ hM (ψ := fun u => ψ (-u))
    (hψ_cont.comp continuous_neg) (fun u => hψ_bound (-u))
  rw [hneg_int] at hb2
  change |(∫ t in (0 : ℝ)..(2 * Real.pi), g t) - 2 * ∫ u in (-Real.pi)..Real.pi, ψ u| ≤ _
  rw [hsplit, hsecond]
  have hrew : ((∫ t in (-Real.pi / 2)..(Real.pi / 2), g t) +
      ∫ s in (-Real.pi / 2)..(Real.pi / 2), (2 * ρ / kleinD ρ s) * ψ (-kleinTheta ρ s)) -
      2 * ∫ u in (-Real.pi)..Real.pi, ψ u =
      ((∫ t in (-Real.pi / 2)..(Real.pi / 2), (2 * ρ / kleinD ρ t) * ψ (kleinTheta ρ t)) -
        ∫ u in (-Real.pi)..Real.pi, ψ u) +
      ((∫ s in (-Real.pi / 2)..(Real.pi / 2), (2 * ρ / kleinD ρ s) * ψ (-kleinTheta ρ s)) -
        ∫ u in (-Real.pi)..Real.pi, ψ u) := by dsimp only [g]; ring
  rw [hrew]
  have htri := abs_add_le
    ((∫ t in (-Real.pi / 2)..(Real.pi / 2), (2 * ρ / kleinD ρ t) * ψ (kleinTheta ρ t)) -
      ∫ u in (-Real.pi)..Real.pi, ψ u)
    ((∫ s in (-Real.pi / 2)..(Real.pi / 2), (2 * ρ / kleinD ρ s) * ψ (-kleinTheta ρ s)) -
      ∫ u in (-Real.pi)..Real.pi, ψ u)
  linarith

/-! ## 5. Uniform `C²` bounds on `kleinH` and global angular ODE flow `kleinSol` (§2.1) -/

/-- Partial derivative `∂_z kleinH c n₀ z u`. -/
noncomputable def kleinHz (c : ℝ) (n₀ : ℕ) (z u : ℝ) : ℝ :=
  deriv kleinF (z + ((kleinPrime n₀ + 1 : ℕ) : ℝ) * u) *
    kleinK c (z + (kleinPrime n₀ : ℝ) * u) +
  kleinF (z + ((kleinPrime n₀ + 1 : ℕ) : ℝ) * u) *
    deriv (kleinK c) (z + (kleinPrime n₀ : ℝ) * u)

lemma kleinH_hasDerivAt_z {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (n₀ : ℕ) (z u : ℝ) :
    HasDerivAt (fun w => kleinH c n₀ w u) (kleinHz c n₀ z u) z := by
  unfold kleinH kleinHz
  have hF_diff : DifferentiableAt ℝ kleinF (z + ((kleinPrime n₀ + 1 : ℕ) : ℝ) * u) :=
    (kleinF_analytic _ (mem_univ _)).differentiableAt
  have hK_diff : DifferentiableAt ℝ (kleinK c) (z + (kleinPrime n₀ : ℝ) * u) :=
    (kleinK_analytic hc0 hc1 _ (mem_univ _)).differentiableAt
  have hF : HasDerivAt (fun w => kleinF (w + ((kleinPrime n₀ + 1 : ℕ) : ℝ) * u))
      (deriv kleinF (z + ((kleinPrime n₀ + 1 : ℕ) : ℝ) * u)) z := by
    simpa [Function.comp_def] using hF_diff.hasDerivAt.comp z ((hasDerivAt_id z).add_const _)
  have hK : HasDerivAt (fun w => kleinK c (w + (kleinPrime n₀ : ℝ) * u))
      (deriv (kleinK c) (z + (kleinPrime n₀ : ℝ) * u)) z := by
    simpa [Function.comp_def] using hK_diff.hasDerivAt.comp z ((hasDerivAt_id z).add_const _)
  exact hF.mul hK

/-- Any `2π`-periodic continuous function on `ℝ` is globally bounded. -/
lemma periodic_continuous_bounded {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_per : ∀ x, f (x + 2 * Real.pi) = f x) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |f x| ≤ M := by
  have hne : (Icc (0 : ℝ) (2 * Real.pi)).Nonempty := ⟨0, le_rfl, by positivity⟩
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn hne hf_cont.abs.continuousOn
  refine ⟨|f x₀|, abs_nonneg _, fun x => ?_⟩
  set k : ℤ := ⌊x / (2 * Real.pi)⌋
  set y : ℝ := x - (k : ℝ) * (2 * Real.pi)
  have hy_mem : y ∈ Icc (0 : ℝ) (2 * Real.pi) := by
    have hle := Int.floor_le (x / (2 * Real.pi))
    have hlt := Int.lt_floor_add_one (x / (2 * Real.pi))
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    constructor
    · have := (le_div_iff₀ h2pi).mp hle; dsimp only [y]; linarith
    · have := (div_lt_iff₀ h2pi).mp hlt; dsimp only [y]; linarith
  have hshift : ∀ n : ℤ, f (y + (n : ℝ) * (2 * Real.pi)) = f y := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have hrew : y + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
          (y + ((n : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
        push_cast; ring
      rw [hrew, hf_per, ih]
    | pred n ih =>
      have h1 : y + (((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi =
          y + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [← hf_per, h1, ih]
  have hxy : f x = f y := by
    have : x = y + (k : ℝ) * (2 * Real.pi) := by dsimp only [y]; ring
    rw [this, hshift k]
  rw [hxy]
  exact hx₀ hy_mem

lemma periodic_deriv {f : ℝ → ℝ} (hf_per : ∀ x, f (x + 2 * Real.pi) = f x) (x : ℝ) :
    deriv f (x + 2 * Real.pi) = deriv f x := by
  have hcomp : (fun s => f (s + 2 * Real.pi)) = f := funext hf_per
  have := deriv_comp_add_const f (2 * Real.pi) x
  rw [hcomp] at this
  exact this.symm

/-- Global uniform bounds on `kleinH`, `kleinHz`, and their `z`-Lipschitz constants. -/
theorem kleinH_uniform_bounds {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (n₀ : ℕ) :
    ∃ M₀ M₁ M₂ : ℝ, 0 < M₀ ∧ 0 < M₁ ∧ 0 < M₂ ∧
      (∀ z u, |kleinH c n₀ z u| ≤ M₀) ∧
      (∀ z u, |kleinHz c n₀ z u| ≤ M₁) ∧
      (∀ z₁ z₂ u, |kleinH c n₀ z₁ u - kleinH c n₀ z₂ u| ≤ M₁ * |z₁ - z₂|) ∧
      (∀ z₁ z₂ u, |kleinHz c n₀ z₁ u - kleinHz c n₀ z₂ u| ≤ M₂ * |z₁ - z₂|) := by
  have hF_an : AnalyticOnNhd ℝ kleinF Set.univ := kleinF_analytic
  have hK_an : AnalyticOnNhd ℝ (kleinK c) Set.univ := kleinK_analytic hc0 hc1
  have hF1_an : AnalyticOnNhd ℝ (deriv kleinF) Set.univ := hF_an.deriv
  have hF2_an : AnalyticOnNhd ℝ (deriv (deriv kleinF)) Set.univ := hF1_an.deriv
  have hK1_an : AnalyticOnNhd ℝ (deriv (kleinK c)) Set.univ := hK_an.deriv
  have hK2_an : AnalyticOnNhd ℝ (deriv (deriv (kleinK c))) Set.univ := hK1_an.deriv
  obtain ⟨bF0, hbF0, hF0⟩ := periodic_continuous_bounded
    (continuous_iff_continuousAt.mpr fun x => (hF_an x (mem_univ _)).continuousAt) kleinF_periodic
  obtain ⟨bF1, hbF1, hF1⟩ := periodic_continuous_bounded
    (continuous_iff_continuousAt.mpr fun x => (hF1_an x (mem_univ _)).continuousAt)
    (periodic_deriv kleinF_periodic)
  obtain ⟨bF2, hbF2, hF2⟩ := periodic_continuous_bounded
    (continuous_iff_continuousAt.mpr fun x => (hF2_an x (mem_univ _)).continuousAt)
    (periodic_deriv (periodic_deriv kleinF_periodic))
  obtain ⟨bK0, hbK0, hK0⟩ := periodic_continuous_bounded
    (continuous_iff_continuousAt.mpr fun x => (hK_an x (mem_univ _)).continuousAt) (kleinK_periodic c)
  obtain ⟨bK1, hbK1, hK1⟩ := periodic_continuous_bounded
    (continuous_iff_continuousAt.mpr fun x => (hK1_an x (mem_univ _)).continuousAt)
    (periodic_deriv (kleinK_periodic c))
  obtain ⟨bK2, hbK2, hK2⟩ := periodic_continuous_bounded
    (continuous_iff_continuousAt.mpr fun x => (hK2_an x (mem_univ _)).continuousAt)
    (periodic_deriv (periodic_deriv (kleinK_periodic c)))
  set M₀ := bF0 * bK0 + 1
  set M₁ := bF1 * bK0 + bF0 * bK1 + 1
  set M₂ := bF2 * bK0 + 2 * bF1 * bK1 + bF0 * bK2 + 1
  have hM0 : 0 < M₀ := by positivity
  have hM1 : 0 < M₁ := by positivity
  have hM2 : 0 < M₂ := by positivity
  have hH_le : ∀ z u, |kleinH c n₀ z u| ≤ M₀ := fun z u => by
    unfold kleinH; rw [abs_mul]
    have h1 := mul_le_mul (hF0 (z + ((kleinPrime n₀ + 1 : ℕ) : ℝ) * u))
      (hK0 (z + (kleinPrime n₀ : ℝ) * u)) (abs_nonneg _) hbF0
    dsimp only [M₀]; linarith
  have hHz_le : ∀ z u, |kleinHz c n₀ z u| ≤ M₁ := fun z u => by
    unfold kleinHz
    have h1 := abs_add_le
      (deriv kleinF (z + ((kleinPrime n₀ + 1 : ℕ) : ℝ) * u) * kleinK c (z + (kleinPrime n₀ : ℝ) * u))
      (kleinF (z + ((kleinPrime n₀ + 1 : ℕ) : ℝ) * u) * deriv (kleinK c) (z + (kleinPrime n₀ : ℝ) * u))
    rw [abs_mul, abs_mul] at h1
    have h2 := mul_le_mul (hF1 (z + ((kleinPrime n₀ + 1 : ℕ) : ℝ) * u))
      (hK0 (z + (kleinPrime n₀ : ℝ) * u)) (abs_nonneg _) hbF1
    have h3 := mul_le_mul (hF0 (z + ((kleinPrime n₀ + 1 : ℕ) : ℝ) * u))
      (hK1 (z + (kleinPrime n₀ : ℝ) * u)) (abs_nonneg _) hbF0
    dsimp only [M₁]; linarith
  have hHzz_deriv : ∀ z u,
      HasDerivAt (fun w => kleinHz c n₀ w u)
        (deriv (deriv kleinF) (z + ((kleinPrime n₀ + 1 : ℕ) : ℝ) * u) * kleinK c (z + (kleinPrime n₀ : ℝ) * u) +
         2 * deriv kleinF (z + ((kleinPrime n₀ + 1 : ℕ) : ℝ) * u) * deriv (kleinK c) (z + (kleinPrime n₀ : ℝ) * u) +
         kleinF (z + ((kleinPrime n₀ + 1 : ℕ) : ℝ) * u) * deriv (deriv (kleinK c)) (z + (kleinPrime n₀ : ℝ) * u)) z := by
    intro z u
    unfold kleinHz
    have hF0d : HasDerivAt (fun w => kleinF (w + ((kleinPrime n₀ + 1 : ℕ) : ℝ) * u))
        (deriv kleinF (z + ((kleinPrime n₀ + 1 : ℕ) : ℝ) * u)) z := by
      simpa [Function.comp_def] using
        (hF_an _ (mem_univ _)).differentiableAt.hasDerivAt.comp z ((hasDerivAt_id z).add_const _)
    have hF1d : HasDerivAt (fun w => deriv kleinF (w + ((kleinPrime n₀ + 1 : ℕ) : ℝ) * u))
        (deriv (deriv kleinF) (z + ((kleinPrime n₀ + 1 : ℕ) : ℝ) * u)) z := by
      simpa [Function.comp_def] using
        (hF1_an _ (mem_univ _)).differentiableAt.hasDerivAt.comp z ((hasDerivAt_id z).add_const _)
    have hK0d : HasDerivAt (fun w => kleinK c (w + (kleinPrime n₀ : ℝ) * u))
        (deriv (kleinK c) (z + (kleinPrime n₀ : ℝ) * u)) z := by
      simpa [Function.comp_def] using
        (hK_an _ (mem_univ _)).differentiableAt.hasDerivAt.comp z ((hasDerivAt_id z).add_const _)
    have hK1d : HasDerivAt (fun w => deriv (kleinK c) (w + (kleinPrime n₀ : ℝ) * u))
        (deriv (deriv (kleinK c)) (z + (kleinPrime n₀ : ℝ) * u)) z := by
      simpa [Function.comp_def] using
        (hK1_an _ (mem_univ _)).differentiableAt.hasDerivAt.comp z ((hasDerivAt_id z).add_const _)
    convert (hF1d.mul hK0d).add (hF0d.mul hK1d) using 1; ring
  have hH_lip : ∀ z₁ z₂ u, |kleinH c n₀ z₁ u - kleinH c n₀ z₂ u| ≤ M₁ * |z₁ - z₂| := by
    intro z₁ z₂ u
    have hlip := lipschitzWith_of_nnNorm_deriv_le
      (f := fun w => kleinH c n₀ w u) (C := ⟨M₁, le_of_lt hM1⟩)
      (fun w => (kleinH_hasDerivAt_z hc0 hc1 n₀ w u).differentiableAt)
      (fun w => by
        rw [(kleinH_hasDerivAt_z hc0 hc1 n₀ w u).deriv]
        exact_mod_cast hHz_le w u)
    have hd := hlip.dist_le_mul z₁ z₂
    rw [Real.dist_eq, Real.dist_eq] at hd
    exact hd
  have hHz_lip : ∀ z₁ z₂ u, |kleinHz c n₀ z₁ u - kleinHz c n₀ z₂ u| ≤ M₂ * |z₁ - z₂| := by
    intro z₁ z₂ u
    have hlip := lipschitzWith_of_nnNorm_deriv_le
      (f := fun w => kleinHz c n₀ w u) (C := ⟨M₂, le_of_lt hM2⟩)
      (fun w => (hHzz_deriv w u).differentiableAt)
      (fun w => by
        rw [(hHzz_deriv w u).deriv]
        change |deriv (deriv kleinF) (w + ((kleinPrime n₀ + 1 : ℕ) : ℝ) * u) * kleinK c (w + (kleinPrime n₀ : ℝ) * u) +
          2 * deriv kleinF (w + ((kleinPrime n₀ + 1 : ℕ) : ℝ) * u) * deriv (kleinK c) (w + (kleinPrime n₀ : ℝ) * u) +
          kleinF (w + ((kleinPrime n₀ + 1 : ℕ) : ℝ) * u) * deriv (deriv (kleinK c)) (w + (kleinPrime n₀ : ℝ) * u)| ≤ M₂
        have ht1 := abs_add_le
          (deriv (deriv kleinF) (w + ((kleinPrime n₀ + 1 : ℕ) : ℝ) * u) * kleinK c (w + (kleinPrime n₀ : ℝ) * u) +
           2 * deriv kleinF (w + ((kleinPrime n₀ + 1 : ℕ) : ℝ) * u) * deriv (kleinK c) (w + (kleinPrime n₀ : ℝ) * u))
          (kleinF (w + ((kleinPrime n₀ + 1 : ℕ) : ℝ) * u) * deriv (deriv (kleinK c)) (w + (kleinPrime n₀ : ℝ) * u))
        have ht2 := abs_add_le
          (deriv (deriv kleinF) (w + ((kleinPrime n₀ + 1 : ℕ) : ℝ) * u) * kleinK c (w + (kleinPrime n₀ : ℝ) * u))
          (2 * deriv kleinF (w + ((kleinPrime n₀ + 1 : ℕ) : ℝ) * u) * deriv (kleinK c) (w + (kleinPrime n₀ : ℝ) * u))
        rw [abs_mul] at ht1
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at ht2
        have h1 := mul_le_mul (hF2 (w + ((kleinPrime n₀ + 1 : ℕ) : ℝ) * u))
          (hK0 (w + (kleinPrime n₀ : ℝ) * u)) (abs_nonneg _) hbF2
        have h2 := mul_le_mul (hF1 (w + ((kleinPrime n₀ + 1 : ℕ) : ℝ) * u))
          (hK1 (w + (kleinPrime n₀ : ℝ) * u)) (abs_nonneg _) hbF1
        have h3 := mul_le_mul (hF0 (w + ((kleinPrime n₀ + 1 : ℕ) : ℝ) * u))
          (hK2 (w + (kleinPrime n₀ : ℝ) * u)) (abs_nonneg _) hbF0
        dsimp only [M₂]; linarith)
    have hd := hlip.dist_le_mul z₁ z₂
    rw [Real.dist_eq, Real.dist_eq] at hd
    exact hd
  exact ⟨M₀, M₁, M₂, hM0, hM1, hM2, hH_le, hHz_le, hH_lip, hHz_lip⟩

/-! ## 6. Angular ODE flow `kleinSol`, return maps `kleinQ`, `kleinR`, `kleinP`, and `C¹` limit -/

/-- Compact time domain `[0, 2π]` for one full turn of the angular ODE. -/
abbrev KleinDom : Type := Set.Icc (0 : ℝ) (2 * Real.pi)

/-- Continuous clamping map `ℝ → [0, 2π]`. -/
noncomputable def kleinClamp (t : ℝ) : KleinDom :=
  ⟨max 0 (min (2 * Real.pi) t),
    ⟨le_max_left _ _, max_le (by positivity) (min_le_left _ _)⟩⟩

lemma kleinClamp_continuous : Continuous kleinClamp :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

lemma kleinClamp_eq_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (2 * Real.pi)) :
    (kleinClamp t : ℝ) = t := by
  dsimp only [kleinClamp]
  rw [min_eq_right ht.2, max_eq_right ht.1]

/-- Effective angular scaling parameter `ρ = a / (q_n + 1)`. -/
noncomputable def kleinRho (n₀ : ℕ) (a : ℝ) : ℝ :=
  (((kleinPrime n₀ + 1 : ℕ) : ℝ))⁻¹ * a

lemma kleinRho_pos (n₀ : ℕ) {a : ℝ} (ha : 0 < a) : 0 < kleinRho n₀ a :=
  mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos _))) ha

lemma kleinRho_le_a (n₀ : ℕ) {a : ℝ} (ha : 0 < a) : kleinRho n₀ a ≤ a := by
  unfold kleinRho
  have h1 : (1 : ℝ) ≤ ((kleinPrime n₀ + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_pos (kleinPrime n₀)
  have hinv : (((kleinPrime n₀ + 1 : ℕ) : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  nlinarith

/-- Right-hand side of the angular ODE `dz/dt = a * (2ρ / D(ρ, t)) * H(z, θ(ρ, t))`. -/
noncomputable def kleinAngularRHS (c : ℝ) (n₀ : ℕ) (a : ℝ) (t z : ℝ) : ℝ :=
  let ρ := kleinRho n₀ a
  a * (2 * ρ / kleinD ρ t) * kleinH c n₀ z (kleinTheta ρ t)

lemma kleinAngularRHS_continuous_comp {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (n₀ : ℕ)
    {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun s : ℝ => kleinAngularRHS c n₀ a s (f s)) := by
  unfold kleinAngularRHS kleinH
  have hρ := kleinRho_pos n₀ ha
  have hD : Continuous (fun s : ℝ => a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s)) :=
    continuous_const.mul (continuous_const.div
      (continuous_const.add (Real.continuous_sin.pow 2))
      (fun s => ne_of_gt (kleinD_pos hρ s)))
  have hθ : Continuous (kleinTheta (kleinRho n₀ a)) :=
    continuous_const.mul (Real.continuous_arctan.comp (Real.continuous_sin.div_const _))
  have hF_cont : Continuous kleinF :=
    continuous_iff_continuousAt.mpr fun x => (kleinF_analytic x (mem_univ _)).continuousAt
  have hK_cont : Continuous (kleinK c) :=
    continuous_iff_continuousAt.mpr fun x => (kleinK_analytic hc0 hc1 x (mem_univ _)).continuousAt
  exact hD.mul ((hF_cont.comp (hf.add (continuous_const.mul hθ))).mul
    (hK_cont.comp (hf.add (continuous_const.mul hθ))))

lemma kleinAngularRHS_continuousOn_comp {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (n₀ : ℕ)
    {a : ℝ} (ha : 0 < a) {S : Set ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f S) :
    ContinuousOn (fun s : ℝ => kleinAngularRHS c n₀ a s (f s)) S := by
  unfold kleinAngularRHS kleinH
  have hρ := kleinRho_pos n₀ ha
  have hD : ContinuousOn (fun s : ℝ => a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s)) S :=
    (continuous_const.mul (continuous_const.div
      (continuous_const.add (Real.continuous_sin.pow 2))
      (fun s => ne_of_gt (kleinD_pos hρ s)))).continuousOn
  have hθ : ContinuousOn (kleinTheta (kleinRho n₀ a)) S :=
    (continuous_const.mul (Real.continuous_arctan.comp (Real.continuous_sin.div_const _))).continuousOn
  have hF_cont : Continuous kleinF :=
    continuous_iff_continuousAt.mpr fun x => (kleinF_analytic x (mem_univ _)).continuousAt
  have hK_cont : Continuous (kleinK c) :=
    continuous_iff_continuousAt.mpr fun x => (kleinK_analytic hc0 hc1 x (mem_univ _)).continuousAt
  exact hD.mul ((hF_cont.comp_continuousOn (hf.add (continuousOn_const.mul hθ))).mul
    (hK_cont.comp_continuousOn (hf.add (continuousOn_const.mul hθ))))

/-- Integral weight over `[0, t]` for `t ∈ [0, 2π]` is at most `4π`. -/
lemma integral_weight_le_four_pi {ρ : ℝ} (hρ : 0 < ρ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) (2 * Real.pi)) :
    ∫ s in (0 : ℝ)..t, (2 * ρ / kleinD ρ s) ≤ 4 * Real.pi := by
  have hcont : Continuous (fun s => 2 * ρ / kleinD ρ s) :=
    continuous_const.div (continuous_const.add (Real.continuous_sin.pow 2))
      (fun s => ne_of_gt (kleinD_pos hρ s))
  have hnn : ∀ s, 0 ≤ 2 * ρ / kleinD ρ s := fun s =>
    div_nonneg (by positivity) (le_of_lt (kleinD_pos hρ s))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 t)
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) t (2 * Real.pi))
  have hrem_nn : 0 ≤ ∫ s in t..(2 * Real.pi), (2 * ρ / kleinD ρ s) :=
    intervalIntegral.integral_nonneg ht.2 (fun s _ => hnn s)
  linarith [integral_weight_full_turn hρ]

/-- Picard integral operator on `C([0, 2π], ℝ)` for the angular ODE. -/
noncomputable def kleinPicardOp {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (n₀ : ℕ)
    {a : ℝ} (ha : 0 < a) (z₀ : ℝ) (u : C(KleinDom, ℝ)) : C(KleinDom, ℝ) where
  toFun t := z₀ + ∫ s in (0 : ℝ)..(t : ℝ), kleinAngularRHS c n₀ a s (u (kleinClamp s))
  continuous_toFun := by
    have hcont := kleinAngularRHS_continuous_comp hc0 hc1 n₀ ha (u.continuous.comp kleinClamp_continuous)
    have hprim := intervalIntegral.continuous_primitive
      (fun a₁ b₁ => hcont.intervalIntegrable (μ := MeasureTheory.volume) a₁ b₁) 0
    exact continuous_const.add (hprim.comp continuous_subtypeVal)

/-- Picard operator is a contraction with factor `4π M₁ a` whenever `4π M₁ a < 1`. -/
lemma kleinPicardOp_contracting {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (n₀ : ℕ)
    {a M₁ : ℝ} (ha : 0 < a) (hM1 : 0 < M₁)
    (hH_lip : ∀ z₁ z₂ u, |kleinH c n₀ z₁ u - kleinH c n₀ z₂ u| ≤ M₁ * |z₁ - z₂|)
    (hcontr : 4 * Real.pi * M₁ * a < 1) (z₀ : ℝ) :
    ContractingWith ⟨4 * Real.pi * M₁ * a, by positivity⟩ (kleinPicardOp hc0 hc1 n₀ ha z₀) := by
  set K : NNReal := ⟨4 * Real.pi * M₁ * a, by positivity⟩
  refine ⟨hcontr, LipschitzWith.of_dist_le_mul fun u₁ u₂ => ?_⟩
  rw [dist_eq_norm]
  refine (ContinuousMap.norm_le _ (mul_nonneg K.2 dist_nonneg)).mpr fun t => ?_
  have hρ := kleinRho_pos n₀ ha
  have hcont₁ := kleinAngularRHS_continuous_comp hc0 hc1 n₀ ha (u₁.continuous.comp kleinClamp_continuous)
  have hcont₂ := kleinAngularRHS_continuous_comp hc0 hc1 n₀ ha (u₂.continuous.comp kleinClamp_continuous)
  have hdiff : (kleinPicardOp hc0 hc1 n₀ ha z₀ u₁ - kleinPicardOp hc0 hc1 n₀ ha z₀ u₂) t =
      ∫ s in (0 : ℝ)..(t : ℝ),
        (kleinAngularRHS c n₀ a s (u₁ (kleinClamp s)) -
         kleinAngularRHS c n₀ a s (u₂ (kleinClamp s))) := by
    change (z₀ + ∫ s in (0 : ℝ)..(t : ℝ), kleinAngularRHS c n₀ a s (u₁ (kleinClamp s))) -
      (z₀ + ∫ s in (0 : ℝ)..(t : ℝ), kleinAngularRHS c n₀ a s (u₂ (kleinClamp s))) = _
    rw [add_sub_add_left_eq_sub]
    exact (intervalIntegral.integral_sub
      (f := fun s => kleinAngularRHS c n₀ a s (u₁ (kleinClamp s)))
      (g := fun s => kleinAngularRHS c n₀ a s (u₂ (kleinClamp s)))
      (hcont₁.intervalIntegrable (μ := MeasureTheory.volume) _ _)
      (hcont₂.intervalIntegrable (μ := MeasureTheory.volume) _ _)).symm
  rw [hdiff, Real.norm_eq_abs]
  have hw_cont : Continuous (fun s : ℝ => a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) *
      (M₁ * dist u₁ u₂)) :=
    (continuous_const.mul (continuous_const.div
      (continuous_const.add (Real.continuous_sin.pow 2))
      (fun s => ne_of_gt (kleinD_pos hρ s)))).mul continuous_const
  calc |∫ s in (0 : ℝ)..(t : ℝ),
          (kleinAngularRHS c n₀ a s (u₁ (kleinClamp s)) -
           kleinAngularRHS c n₀ a s (u₂ (kleinClamp s)))|
      ≤ ∫ s in (0 : ℝ)..(t : ℝ),
          |kleinAngularRHS c n₀ a s (u₁ (kleinClamp s)) -
           kleinAngularRHS c n₀ a s (u₂ (kleinClamp s))| :=
        intervalIntegral.abs_integral_le_integral_abs t.2.1
    _ ≤ ∫ s in (0 : ℝ)..(t : ℝ),
          a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) * (M₁ * dist u₁ u₂) := by
        refine intervalIntegral.integral_mono_on t.2.1
          ((hcont₁.sub hcont₂).abs.intervalIntegrable (μ := MeasureTheory.volume) _ _)
          (hw_cont.intervalIntegrable (μ := MeasureTheory.volume) _ _) fun s _ => ?_
        unfold kleinAngularRHS
        rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg (le_of_lt ha)
          (div_nonneg (by positivity) (le_of_lt (kleinD_pos hρ s))))]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (le_of_lt ha)
          (div_nonneg (by positivity) (le_of_lt (kleinD_pos hρ s))))
        calc |kleinH c n₀ (u₁ (kleinClamp s)) _ - kleinH c n₀ (u₂ (kleinClamp s)) _|
            ≤ M₁ * |u₁ (kleinClamp s) - u₂ (kleinClamp s)| := hH_lip _ _ _
          _ ≤ M₁ * dist u₁ u₂ := mul_le_mul_of_nonneg_left
              (by
                have hd := ContinuousMap.dist_apply_le_dist (f := u₁) (g := u₂) (kleinClamp s)
                rwa [Real.dist_eq] at hd)
              (le_of_lt hM1)
    _ = (a * (M₁ * dist u₁ u₂)) * ∫ s in (0 : ℝ)..(t : ℝ), (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) := by
        have hrew : (fun s : ℝ => a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) * (M₁ * dist u₁ u₂)) =
            fun s => (a * (M₁ * dist u₁ u₂)) * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) := by
          funext s; ring
        rw [hrew, intervalIntegral.integral_const_mul]
    _ ≤ (a * (M₁ * dist u₁ u₂)) * (4 * Real.pi) :=
        mul_le_mul_of_nonneg_left (integral_weight_le_four_pi hρ t.2) (mul_nonneg (le_of_lt ha) (mul_nonneg (le_of_lt hM1) dist_nonneg))
    _ = ↑K * dist u₁ u₂ := by
        change (a * (M₁ * dist u₁ u₂)) * (4 * Real.pi) = (4 * Real.pi * M₁ * a) * dist u₁ u₂
        ring

/-- Existence of a unique solution of the angular ODE on `[0, 2π]` for small `a > 0`. -/
lemma exists_kleinSol_aux {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (n₀ : ℕ)
    {a M₁ : ℝ} (ha : 0 < a) (hM1 : 0 < M₁)
    (hH_lip : ∀ z₁ z₂ u, |kleinH c n₀ z₁ u - kleinH c n₀ z₂ u| ≤ M₁ * |z₁ - z₂|)
    (hcontr : 4 * Real.pi * M₁ * a < 1) (z₀ : ℝ) :
    ∃ u : C(KleinDom, ℝ), kleinPicardOp hc0 hc1 n₀ ha z₀ u = u := by
  have hcw := kleinPicardOp_contracting hc0 hc1 n₀ ha hM1 hH_lip hcontr z₀
  obtain ⟨u, hu, _, _⟩ := hcw.exists_fixedPoint (ContinuousMap.const KleinDom z₀) (edist_ne_top _ _)
  exact ⟨u, hu⟩

/-- Uniqueness of integral-equation solutions on `[0, T]` (`0 ≤ T ≤ 2π`) when `4π M₁ a < 1`. -/
lemma kleinSol_unique_on_Icc {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (n₀ : ℕ)
    {a M₁ T : ℝ} (ha : 0 < a) (hM1 : 0 < M₁)
    (hH_lip : ∀ z₁ z₂ u, |kleinH c n₀ z₁ u - kleinH c n₀ z₂ u| ≤ M₁ * |z₁ - z₂|)
    (hcontr : 4 * Real.pi * M₁ * a < 1)
    (hT0 : 0 ≤ T) (hT2 : T ≤ 2 * Real.pi)
    {w₁ w₂ : ℝ → ℝ}
    (hw₁_cont : ContinuousOn w₁ (Icc 0 T)) (hw₂_cont : ContinuousOn w₂ (Icc 0 T))
    (hw₁_eq : ∀ t ∈ Icc 0 T, w₁ t = w₁ 0 + ∫ s in (0 : ℝ)..t, kleinAngularRHS c n₀ a s (w₁ s))
    (hw₂_eq : ∀ t ∈ Icc 0 T, w₂ t = w₂ 0 + ∫ s in (0 : ℝ)..t, kleinAngularRHS c n₀ a s (w₂ s)) :
    ∀ t ∈ Icc 0 T, |w₁ t - w₂ t| ≤ |w₁ 0 - w₂ 0| / (1 - 4 * Real.pi * M₁ * a) := by
  have hne : (Icc (0 : ℝ) T).Nonempty := ⟨0, le_rfl, hT0⟩
  obtain ⟨t_max, ht_max, hmax⟩ := isCompact_Icc.exists_isMaxOn hne (hw₁_cont.sub hw₂_cont).abs
  set D := |w₁ t_max - w₂ t_max|
  have hρ := kleinRho_pos n₀ ha
  have hD_le : D ≤ |w₁ 0 - w₂ 0| + (4 * Real.pi * M₁ * a) * D := by
    have hcont_rhs1 := kleinAngularRHS_continuousOn_comp hc0 hc1 n₀ ha
      (hw₁_cont.mono (Icc_subset_Icc_right ht_max.2))
    have hcont_rhs2 := kleinAngularRHS_continuousOn_comp hc0 hc1 n₀ ha
      (hw₂_cont.mono (Icc_subset_Icc_right ht_max.2))
    have hint1 : IntervalIntegrable (fun s => kleinAngularRHS c n₀ a s (w₁ s)) MeasureTheory.volume 0 t_max :=
      hcont_rhs1.intervalIntegrable_of_Icc ht_max.1
    have hint2 : IntervalIntegrable (fun s => kleinAngularRHS c n₀ a s (w₂ s)) MeasureTheory.volume 0 t_max :=
      hcont_rhs2.intervalIntegrable_of_Icc ht_max.1
    have hrew : (w₁ 0 + ∫ s in (0 : ℝ)..t_max, kleinAngularRHS c n₀ a s (w₁ s)) -
        (w₂ 0 + ∫ s in (0 : ℝ)..t_max, kleinAngularRHS c n₀ a s (w₂ s)) =
        (w₁ 0 - w₂ 0) + ∫ s in (0 : ℝ)..t_max,
          (kleinAngularRHS c n₀ a s (w₁ s) - kleinAngularRHS c n₀ a s (w₂ s)) := by
      have hsub := intervalIntegral.integral_sub hint1 hint2
      linarith
    have hD_eq : D = |(w₁ 0 - w₂ 0) + ∫ s in (0 : ℝ)..t_max,
        (kleinAngularRHS c n₀ a s (w₁ s) - kleinAngularRHS c n₀ a s (w₂ s))| := by
      dsimp only [D]
      rw [hw₁_eq t_max ht_max, hw₂_eq t_max ht_max, hrew]
    have htri := abs_add_le (w₁ 0 - w₂ 0)
      (∫ s in (0 : ℝ)..t_max, (kleinAngularRHS c n₀ a s (w₁ s) - kleinAngularRHS c n₀ a s (w₂ s)))
    have hw_cont : Continuous (fun s => a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) * (M₁ * D)) :=
      (continuous_const.mul (continuous_const.div
        (continuous_const.add (Real.continuous_sin.pow 2))
        (fun s => ne_of_gt (kleinD_pos hρ s)))).mul continuous_const
    have hint_le : |∫ s in (0 : ℝ)..t_max,
        (kleinAngularRHS c n₀ a s (w₁ s) - kleinAngularRHS c n₀ a s (w₂ s))| ≤
        (4 * Real.pi * M₁ * a) * D := by
      calc |∫ s in (0 : ℝ)..t_max,
              (kleinAngularRHS c n₀ a s (w₁ s) - kleinAngularRHS c n₀ a s (w₂ s))|
          ≤ ∫ s in (0 : ℝ)..t_max,
              |kleinAngularRHS c n₀ a s (w₁ s) - kleinAngularRHS c n₀ a s (w₂ s)| :=
            intervalIntegral.abs_integral_le_integral_abs ht_max.1
        _ ≤ ∫ s in (0 : ℝ)..t_max,
              a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) * (M₁ * D) := by
            refine intervalIntegral.integral_mono_on ht_max.1
              ((hcont_rhs1.sub hcont_rhs2).abs.intervalIntegrable_of_Icc ht_max.1)
              (hw_cont.intervalIntegrable (μ := MeasureTheory.volume) _ _) fun s hs => ?_
            unfold kleinAngularRHS
            rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg (le_of_lt ha)
              (div_nonneg (by positivity) (le_of_lt (kleinD_pos hρ s))))]
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (le_of_lt ha)
              (div_nonneg (by positivity) (le_of_lt (kleinD_pos hρ s))))
            exact le_trans (hH_lip _ _ _)
              (mul_le_mul_of_nonneg_left (hmax ⟨hs.1, le_trans hs.2 ht_max.2⟩) (le_of_lt hM1))
        _ = (a * (M₁ * D)) * ∫ s in (0 : ℝ)..t_max, (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) := by
            have hfun : (fun s => a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) * (M₁ * D)) =
                fun s => (a * (M₁ * D)) * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) := by
              funext s; ring
            rw [hfun, intervalIntegral.integral_const_mul]
        _ ≤ (a * (M₁ * D)) * (4 * Real.pi) :=
            mul_le_mul_of_nonneg_left
              (integral_weight_le_four_pi hρ ⟨ht_max.1, le_trans ht_max.2 hT2⟩)
              (mul_nonneg (le_of_lt ha) (mul_nonneg (le_of_lt hM1) (abs_nonneg _)))
        _ = (4 * Real.pi * M₁ * a) * D := by ring
    calc D = |(w₁ 0 - w₂ 0) + ∫ s in (0 : ℝ)..t_max,
            (kleinAngularRHS c n₀ a s (w₁ s) - kleinAngularRHS c n₀ a s (w₂ s))| := hD_eq
      _ ≤ |w₁ 0 - w₂ 0| + |∫ s in (0 : ℝ)..t_max,
            (kleinAngularRHS c n₀ a s (w₁ s) - kleinAngularRHS c n₀ a s (w₂ s))| := htri
      _ ≤ |w₁ 0 - w₂ 0| + (4 * Real.pi * M₁ * a) * D := add_le_add_right hint_le _
  have hD_bound : D ≤ |w₁ 0 - w₂ 0| / (1 - 4 * Real.pi * M₁ * a) := by
    rw [le_div_iff₀ (by linarith)]
    have hmul : D * (1 - 4 * Real.pi * M₁ * a) = D - (4 * Real.pi * M₁ * a) * D := by ring
    linarith
  intro t ht
  exact le_trans (hmax ht) hD_bound

/-- Unique angular ODE solution on `[0, 2π]` starting at `z₀`, extended cleanly to `ℝ`
when a fixed point of `kleinPicardOp` exists (and `0` otherwise). -/
noncomputable def kleinSol (c : ℝ) (n₀ : ℕ) (a z₀ : ℝ) : ℝ → ℝ :=
  if h : 0 < c ∧ c < 1 ∧ 0 < a ∧
      ∃ u : C(KleinDom, ℝ),
        ∀ t : KleinDom, u t = z₀ + ∫ s in (0 : ℝ)..(t : ℝ), kleinAngularRHS c n₀ a s (u (kleinClamp s))
  then
    let u := Classical.choose h.2.2.2
    fun t => z₀ + ∫ s in (0 : ℝ)..t, kleinAngularRHS c n₀ a s (u (kleinClamp s))
  else fun _ => z₀

/-- Half-turn map `Q(z₀) = z(π; z₀)`. -/
noncomputable def kleinQ (c : ℝ) (n₀ : ℕ) (a z₀ : ℝ) : ℝ :=
  kleinSol c n₀ a z₀ Real.pi

/-- Klein bottle orientation-reversing half-return `R(z₀) = -Q(z₀)`. -/
noncomputable def kleinR (c : ℝ) (n₀ : ℕ) (a z₀ : ℝ) : ℝ :=
  -kleinQ c n₀ a z₀

/-- Full-turn torus return lift `P(z₀) = z(2π; z₀)`. -/
noncomputable def kleinP (c : ℝ) (n₀ : ℕ) (a z₀ : ℝ) : ℝ :=
  kleinSol c n₀ a z₀ (2 * Real.pi)

/-- Fundamental properties of `kleinSol` when `4π M₁ a < 1`. -/
lemma kleinSol_spec {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (n₀ : ℕ)
    {a M₁ : ℝ} (ha : 0 < a) (hM1 : 0 < M₁)
    (hH_lip : ∀ z₁ z₂ u, |kleinH c n₀ z₁ u - kleinH c n₀ z₂ u| ≤ M₁ * |z₁ - z₂|)
    (hcontr : 4 * Real.pi * M₁ * a < 1) (z₀ : ℝ) :
    Continuous (kleinSol c n₀ a z₀) ∧
    kleinSol c n₀ a z₀ 0 = z₀ ∧
    (∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
      kleinSol c n₀ a z₀ t = z₀ + ∫ s in (0 : ℝ)..t, kleinAngularRHS c n₀ a s (kleinSol c n₀ a z₀ s)) ∧
    (∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (kleinSol c n₀ a z₀) (kleinAngularRHS c n₀ a t (kleinSol c n₀ a z₀ t)) t) := by
  have hex : ∃ u : C(KleinDom, ℝ),
      ∀ t : KleinDom, u t = z₀ + ∫ s in (0 : ℝ)..(t : ℝ), kleinAngularRHS c n₀ a s (u (kleinClamp s)) := by
    obtain ⟨u, hu⟩ := exists_kleinSol_aux hc0 hc1 n₀ ha hM1 hH_lip hcontr z₀
    exact ⟨u, fun t => (congrFun (congrArg DFunLike.coe hu) t).symm⟩
  have hcond : 0 < c ∧ c < 1 ∧ 0 < a ∧
      ∃ u : C(KleinDom, ℝ),
        ∀ t : KleinDom, u t = z₀ + ∫ s in (0 : ℝ)..(t : ℝ), kleinAngularRHS c n₀ a s (u (kleinClamp s)) :=
    ⟨hc0, hc1, ha, hex⟩
  set u := Classical.choose hcond.2.2.2
  have hu : ∀ t : KleinDom, u t = z₀ + ∫ s in (0 : ℝ)..(t : ℝ), kleinAngularRHS c n₀ a s (u (kleinClamp s)) :=
    Classical.choose_spec hcond.2.2.2
  have hsol_eq : kleinSol c n₀ a z₀ = fun t =>
      z₀ + ∫ s in (0 : ℝ)..t, kleinAngularRHS c n₀ a s (u (kleinClamp s)) := by
    unfold kleinSol; rw [dite_eq_left_of_eq_true (eq_true hcond)]
  have hcont_rhs := kleinAngularRHS_continuous_comp hc0 hc1 n₀ ha (u.continuous.comp kleinClamp_continuous)
  have hsol_cont : Continuous (kleinSol c n₀ a z₀) := by
    rw [hsol_eq]
    exact continuous_const.add (intervalIntegral.continuous_primitive
      (fun a₁ b₁ => hcont_rhs.intervalIntegrable (μ := MeasureTheory.volume) a₁ b₁) 0)
  have hsol_0 : kleinSol c n₀ a z₀ 0 = z₀ := by
    rw [hsol_eq]; simp
  have hsol_u : ∀ t (ht : t ∈ Icc (0 : ℝ) (2 * Real.pi)), kleinSol c n₀ a z₀ t = u ⟨t, ht⟩ := by
    intro t ht
    rw [congrFun hsol_eq t, hu ⟨t, ht⟩]
  have hsol_int : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
      kleinSol c n₀ a z₀ t = z₀ + ∫ s in (0 : ℝ)..t, kleinAngularRHS c n₀ a s (kleinSol c n₀ a z₀ s) := by
    intro t ht
    rw [congrFun hsol_eq t]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le ht.1] at hs
    have hs2 : s ∈ Icc (0 : ℝ) (2 * Real.pi) := ⟨hs.1, le_trans hs.2 ht.2⟩
    have hcl : kleinClamp s = ⟨s, hs2⟩ := Subtype.ext (kleinClamp_eq_of_mem hs2)
    rw [hcl, hsol_u s hs2]
  have hsol_deriv : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (kleinSol c n₀ a z₀) (kleinAngularRHS c n₀ a t (kleinSol c n₀ a z₀ t)) t := by
    intro t ht
    have hftc := intervalIntegral.integral_hasDerivAt_right
      (hcont_rhs.intervalIntegrable (μ := MeasureTheory.volume) 0 t)
      (hcont_rhs.stronglyMeasurableAtFilter _ _) hcont_rhs.continuousAt
    have hcl : kleinClamp t = ⟨t, ht⟩ := Subtype.ext (kleinClamp_eq_of_mem ht)
    have h1 : HasDerivAt (fun x => z₀ + ∫ s in (0 : ℝ)..x, kleinAngularRHS c n₀ a s (u (kleinClamp s)))
        (kleinAngularRHS c n₀ a t (u (kleinClamp t))) t := by
      simpa using hftc.const_add z₀
    rw [hcl, ← hsol_u t ht] at h1
    rwa [← hsol_eq] at h1
  exact ⟨hsol_cont, hsol_0, hsol_int, hsol_deriv⟩

/-- Exact involution identity `kleinR (kleinR z₀) = kleinP z₀` (§2.1). -/
theorem kleinR_comp_kleinR {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (n₀ : ℕ)
    {a M₁ : ℝ} (ha : 0 < a) (hM1 : 0 < M₁)
    (hH_lip : ∀ z₁ z₂ u, |kleinH c n₀ z₁ u - kleinH c n₀ z₂ u| ≤ M₁ * |z₁ - z₂|)
    (hcontr : 4 * Real.pi * M₁ * a < 1) (z₀ : ℝ) :
    kleinR c n₀ a (kleinR c n₀ a z₀) = kleinP c n₀ a z₀ := by
  have h1 := kleinSol_spec hc0 hc1 n₀ ha hM1 hH_lip hcontr z₀
  have h2 := kleinSol_spec hc0 hc1 n₀ ha hM1 hH_lip hcontr (kleinR c n₀ a z₀)
  let w : ℝ → ℝ := fun s => -kleinSol c n₀ a z₀ (s + Real.pi)
  have hw_cont : ContinuousOn w (Icc 0 Real.pi) :=
    (h1.1.comp (continuous_id.add continuous_const)).neg.continuousOn
  have hw0 : w 0 = kleinR c n₀ a z₀ := by
    dsimp only [w, kleinR, kleinQ]; simp
  have hw_deriv : ∀ s ∈ Icc (0 : ℝ) Real.pi,
      HasDerivAt w (kleinAngularRHS c n₀ a s (w s)) s := by
    intro s hs
    have hs_mem : s + Real.pi ∈ Icc (0 : ℝ) (2 * Real.pi) :=
      ⟨by linarith [hs.1, Real.pi_pos], by linarith [hs.2]⟩
    have hd := (h1.2.2.2 (s + Real.pi) hs_mem).comp s ((hasDerivAt_id s).add_const Real.pi)
    have hdneg := hd.neg
    have hrhs_eq : -kleinAngularRHS c n₀ a (s + Real.pi) (kleinSol c n₀ a z₀ (s + Real.pi)) =
        kleinAngularRHS c n₀ a s (w s) := by
      dsimp only [w]
      unfold kleinAngularRHS
      dsimp only
      rw [kleinD_shift_pi, kleinTheta_shift_pi]
      have hneg : kleinH c n₀ (-kleinSol c n₀ a z₀ (s + Real.pi)) (kleinTheta (kleinRho n₀ a) s) =
          -kleinH c n₀ (kleinSol c n₀ a z₀ (s + Real.pi)) (-kleinTheta (kleinRho n₀ a) s) := by
        have := kleinH_neg c n₀ (kleinSol c n₀ a z₀ (s + Real.pi)) (-kleinTheta (kleinRho n₀ a) s)
        simpa [neg_neg] using this
      rw [hneg]; ring
    rw [← hrhs_eq]
    have hd_comp : HasDerivAt (fun x => kleinSol c n₀ a z₀ (x + Real.pi))
        (kleinAngularRHS c n₀ a (s + Real.pi) (kleinSol c n₀ a z₀ (s + Real.pi))) s := by
      simpa [Function.comp_def] using hd
    exact hd_comp.neg
  have hw_eq : ∀ t ∈ Icc (0 : ℝ) Real.pi,
      w t = w 0 + ∫ s in (0 : ℝ)..t, kleinAngularRHS c n₀ a s (w s) := by
    intro t ht
    have hcont_rhs := kleinAngularRHS_continuousOn_comp hc0 hc1 n₀ ha
      (hw_cont.mono (Icc_subset_Icc_right ht.2))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => by
        rw [Set.uIcc_of_le ht.1] at hs
        exact hw_deriv s ⟨hs.1, le_trans hs.2 ht.2⟩)
      (hcont_rhs.intervalIntegrable_of_Icc ht.1)
    linarith
  have huniq := kleinSol_unique_on_Icc hc0 hc1 n₀ ha hM1 hH_lip hcontr
    (le_of_lt Real.pi_pos) (by linarith [Real.pi_pos])
    hw_cont (h2.1.continuousOn) hw_eq
    (fun t ht => by
      rw [h2.2.1]; exact h2.2.2.1 t ⟨ht.1, le_trans ht.2 (by linarith [Real.pi_pos])⟩)
    Real.pi ⟨le_of_lt Real.pi_pos, le_rfl⟩
  rw [hw0, h2.2.1, sub_self, abs_zero, zero_div] at huniq
  have heq : w Real.pi = kleinSol c n₀ a (kleinR c n₀ a z₀) Real.pi :=
    sub_eq_zero.mp (abs_nonpos_iff.mp huniq)
  dsimp only [kleinR, kleinQ, kleinP] at heq ⊢
  dsimp only [w] at heq
  rw [show Real.pi + Real.pi = 2 * Real.pi by ring] at heq
  linarith

/-- `2π`-equivariance of `kleinSol`, `kleinQ`, `kleinR`, and `kleinP`. -/
lemma kleinSol_add_two_pi {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (n₀ : ℕ)
    {a M₁ : ℝ} (ha : 0 < a) (hM1 : 0 < M₁)
    (hH_lip : ∀ z₁ z₂ u, |kleinH c n₀ z₁ u - kleinH c n₀ z₂ u| ≤ M₁ * |z₁ - z₂|)
    (hcontr : 4 * Real.pi * M₁ * a < 1) (z₀ : ℝ) :
    ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
      kleinSol c n₀ a (z₀ + 2 * Real.pi) t = kleinSol c n₀ a z₀ t + 2 * Real.pi := by
  have h1 := kleinSol_spec hc0 hc1 n₀ ha hM1 hH_lip hcontr (z₀ + 2 * Real.pi)
  have h2 := kleinSol_spec hc0 hc1 n₀ ha hM1 hH_lip hcontr z₀
  let w : ℝ → ℝ := fun t => kleinSol c n₀ a z₀ t + 2 * Real.pi
  have hw_eq : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
      w t = w 0 + ∫ s in (0 : ℝ)..t, kleinAngularRHS c n₀ a s (w s) := by
    intro t ht
    dsimp only [w]
    rw [h2.2.1]
    have h2t := h2.2.2.1 t ht
    have hper : ∀ s, kleinAngularRHS c n₀ a s (kleinSol c n₀ a z₀ s + 2 * Real.pi) =
        kleinAngularRHS c n₀ a s (kleinSol c n₀ a z₀ s) := fun s => by
      unfold kleinAngularRHS; dsimp only; rw [kleinH_periodic_z]
    simp_rw [hper]; linarith
  intro t ht
  have huniq := kleinSol_unique_on_Icc hc0 hc1 n₀ ha hM1 hH_lip hcontr
    (by positivity) le_rfl h1.1.continuousOn (h2.1.add continuous_const).continuousOn
    (fun s hs => by rw [h1.2.1]; exact h1.2.2.1 s hs) hw_eq t ht
  have h0 : kleinSol c n₀ a (z₀ + 2 * Real.pi) 0 - (kleinSol c n₀ a z₀ 0 + 2 * Real.pi) = 0 := by
    rw [h1.2.1, h2.2.1]; ring
  change |kleinSol c n₀ a (z₀ + 2 * Real.pi) t - (kleinSol c n₀ a z₀ t + 2 * Real.pi)| ≤
      |kleinSol c n₀ a (z₀ + 2 * Real.pi) 0 - (kleinSol c n₀ a z₀ 0 + 2 * Real.pi)| /
        (1 - 4 * Real.pi * M₁ * a) at huniq
  rw [h0, abs_zero, zero_div] at huniq
  exact sub_eq_zero.mp (abs_nonpos_iff.mp huniq)

theorem kleinQ_add_two_pi {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (n₀ : ℕ)
    {a M₁ : ℝ} (ha : 0 < a) (hM1 : 0 < M₁)
    (hH_lip : ∀ z₁ z₂ u, |kleinH c n₀ z₁ u - kleinH c n₀ z₂ u| ≤ M₁ * |z₁ - z₂|)
    (hcontr : 4 * Real.pi * M₁ * a < 1) (z₀ : ℝ) :
    kleinQ c n₀ a (z₀ + 2 * Real.pi) = kleinQ c n₀ a z₀ + 2 * Real.pi :=
  kleinSol_add_two_pi hc0 hc1 n₀ ha hM1 hH_lip hcontr z₀ Real.pi
    ⟨le_of_lt Real.pi_pos, by linarith [Real.pi_pos]⟩

theorem kleinR_add_two_pi {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (n₀ : ℕ)
    {a M₁ : ℝ} (ha : 0 < a) (hM1 : 0 < M₁)
    (hH_lip : ∀ z₁ z₂ u, |kleinH c n₀ z₁ u - kleinH c n₀ z₂ u| ≤ M₁ * |z₁ - z₂|)
    (hcontr : 4 * Real.pi * M₁ * a < 1) (z₀ : ℝ) :
    kleinR c n₀ a (z₀ + 2 * Real.pi) = kleinR c n₀ a z₀ - 2 * Real.pi := by
  unfold kleinR
  rw [kleinQ_add_two_pi hc0 hc1 n₀ ha hM1 hH_lip hcontr z₀]; ring

theorem kleinP_add_two_pi {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (n₀ : ℕ)
    {a M₁ : ℝ} (ha : 0 < a) (hM1 : 0 < M₁)
    (hH_lip : ∀ z₁ z₂ u, |kleinH c n₀ z₁ u - kleinH c n₀ z₂ u| ≤ M₁ * |z₁ - z₂|)
    (hcontr : 4 * Real.pi * M₁ * a < 1) (z₀ : ℝ) :
    kleinP c n₀ a (z₀ + 2 * Real.pi) = kleinP c n₀ a z₀ + 2 * Real.pi :=
  kleinSol_add_two_pi hc0 hc1 n₀ ha hM1 hH_lip hcontr z₀ (2 * Real.pi)
    ⟨by positivity, le_rfl⟩

/-- Deviation bound `|kleinSol z₀ t - z₀| ≤ 4π M₀ a` for `t ∈ [0, 2π]`. -/
lemma kleinSol_sub_le {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (n₀ : ℕ)
    {a M₀ M₁ : ℝ} (ha : 0 < a) (hM0 : 0 < M₀) (hM1 : 0 < M₁)
    (hH_le : ∀ z u, |kleinH c n₀ z u| ≤ M₀)
    (hH_lip : ∀ z₁ z₂ u, |kleinH c n₀ z₁ u - kleinH c n₀ z₂ u| ≤ M₁ * |z₁ - z₂|)
    (hcontr : 4 * Real.pi * M₁ * a < 1) (z₀ : ℝ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (2 * Real.pi)) :
    |kleinSol c n₀ a z₀ t - z₀| ≤ 4 * Real.pi * M₀ * a := by
  have h1 := kleinSol_spec hc0 hc1 n₀ ha hM1 hH_lip hcontr z₀
  have hρ := kleinRho_pos n₀ ha
  rw [h1.2.2.1 t ht, add_sub_cancel_left]
  have hcont_rhs := kleinAngularRHS_continuous_comp hc0 hc1 n₀ ha h1.1
  have hw_cont : Continuous (fun s => (a * M₀) * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s)) :=
    continuous_const.mul (continuous_const.div
      (continuous_const.add (Real.continuous_sin.pow 2))
      (fun s => ne_of_gt (kleinD_pos hρ s)))
  calc |∫ s in (0 : ℝ)..t, kleinAngularRHS c n₀ a s (kleinSol c n₀ a z₀ s)|
      ≤ ∫ s in (0 : ℝ)..t, |kleinAngularRHS c n₀ a s (kleinSol c n₀ a z₀ s)| :=
        intervalIntegral.abs_integral_le_integral_abs ht.1
    _ ≤ ∫ s in (0 : ℝ)..t, (a * M₀) * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) := by
        refine intervalIntegral.integral_mono_on ht.1
          (hcont_rhs.abs.intervalIntegrable (μ := MeasureTheory.volume) _ _)
          (hw_cont.intervalIntegrable (μ := MeasureTheory.volume) _ _) fun s _ => ?_
        unfold kleinAngularRHS
        rw [abs_mul, abs_of_nonneg (mul_nonneg (le_of_lt ha)
          (div_nonneg (by positivity) (le_of_lt (kleinD_pos hρ s))))]
        calc a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) * |kleinH c n₀ _ _|
            ≤ a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) * M₀ :=
              mul_le_mul_of_nonneg_left (hH_le _ _)
                (mul_nonneg (le_of_lt ha) (div_nonneg (by positivity) (le_of_lt (kleinD_pos hρ s))))
          _ = (a * M₀) * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) := by ring
    _ = (a * M₀) * ∫ s in (0 : ℝ)..t, (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ (a * M₀) * (4 * Real.pi) :=
        mul_le_mul_of_nonneg_left (integral_weight_le_four_pi hρ ht) (by positivity)
    _ = 4 * Real.pi * M₀ * a := by ring

/-- Continuous variational operator on `C([0, 2π], ℝ)` solving `v' = a(2ρ/D) H_z(z(t), θ(t)) v`. -/
noncomputable def kleinVarOp {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (n₀ : ℕ)
    {a : ℝ} (ha : 0 < a) (z : ℝ → ℝ) (hz_cont : Continuous z) (v : C(KleinDom, ℝ)) :
    C(KleinDom, ℝ) where
  toFun t := 1 + ∫ s in (0 : ℝ)..(t : ℝ),
    a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) *
      kleinHz c n₀ (z s) (kleinTheta (kleinRho n₀ a) s) * v (kleinClamp s)
  continuous_toFun := by
    have hρ := kleinRho_pos n₀ ha
    have hF_an : AnalyticOnNhd ℝ kleinF Set.univ := kleinF_analytic
    have hK_an : AnalyticOnNhd ℝ (kleinK c) Set.univ := kleinK_analytic hc0 hc1
    have hF_cont : Continuous kleinF :=
      continuous_iff_continuousAt.mpr fun x => (hF_an x (mem_univ _)).continuousAt
    have hF1_cont : Continuous (deriv kleinF) :=
      continuous_iff_continuousAt.mpr fun x => (hF_an.deriv x (mem_univ _)).continuousAt
    have hK_cont : Continuous (kleinK c) :=
      continuous_iff_continuousAt.mpr fun x => (hK_an x (mem_univ _)).continuousAt
    have hK1_cont : Continuous (deriv (kleinK c)) :=
      continuous_iff_continuousAt.mpr fun x => (hK_an.deriv x (mem_univ _)).continuousAt
    have hθ : Continuous (kleinTheta (kleinRho n₀ a)) :=
      continuous_const.mul (Real.continuous_arctan.comp (Real.continuous_sin.div_const _))
    have hHz_cont : Continuous (fun s => kleinHz c n₀ (z s) (kleinTheta (kleinRho n₀ a) s)) := by
      unfold kleinHz
      exact ((hF1_cont.comp (hz_cont.add (continuous_const.mul hθ))).mul
        (hK_cont.comp (hz_cont.add (continuous_const.mul hθ)))).add
        ((hF_cont.comp (hz_cont.add (continuous_const.mul hθ))).mul
          (hK1_cont.comp (hz_cont.add (continuous_const.mul hθ))))
    have hW_cont : Continuous (fun s => a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s)) :=
      continuous_const.mul (continuous_const.div
        (continuous_const.add (Real.continuous_sin.pow 2))
        (fun s => ne_of_gt (kleinD_pos hρ s)))
    have hcont := (hW_cont.mul hHz_cont).mul (v.continuous.comp kleinClamp_continuous)
    have hprim := intervalIntegral.continuous_primitive
      (fun a₁ b₁ => hcont.intervalIntegrable (μ := MeasureTheory.volume) a₁ b₁) 0
    exact continuous_const.add (hprim.comp continuous_subtypeVal)

/-- Variational derivative of `kleinSol` with respect to `z₀` (proved via direct `O(h)`
contraction estimate on the difference quotient, no Banach-space IFT required!). -/
theorem kleinSol_hasDerivAt_z0 {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (n₀ : ℕ)
    {a M₁ M₂ : ℝ} (ha : 0 < a) (hM1 : 0 < M₁) (hM2 : 0 < M₂)
    (hHz_le : ∀ z u, |kleinHz c n₀ z u| ≤ M₁)
    (hH_lip : ∀ z₁ z₂ u, |kleinH c n₀ z₁ u - kleinH c n₀ z₂ u| ≤ M₁ * |z₁ - z₂|)
    (hHz_lip : ∀ z₁ z₂ u, |kleinHz c n₀ z₁ u - kleinHz c n₀ z₂ u| ≤ M₂ * |z₁ - z₂|)
    (hcontr : 4 * Real.pi * M₁ * a < 1 / 2) (z₀ : ℝ) :
    ∃ v : C(KleinDom, ℝ),
      (∀ t : KleinDom, v t = 1 + ∫ s in (0 : ℝ)..(t : ℝ),
        a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) *
          kleinHz c n₀ (kleinSol c n₀ a z₀ s) (kleinTheta (kleinRho n₀ a) s) * v (kleinClamp s)) ∧
      (∀ t : KleinDom, |v t - 1| ≤ 8 * Real.pi * M₁ * a) ∧
      ∀ t : KleinDom, HasDerivAt (fun w => kleinSol c n₀ a w t.1) (v t) z₀ := by
  have hcontr1 : 4 * Real.pi * M₁ * a < 1 := by linarith
  have hρ := kleinRho_pos n₀ ha
  have hsol := kleinSol_spec hc0 hc1 n₀ ha hM1 hH_lip hcontr1 z₀
  -- Step 1: Solve the linear variational fixed point `v` via `ContractingWith`:
  have hvar_cw : ContractingWith ⟨4 * Real.pi * M₁ * a, by positivity⟩
      (kleinVarOp hc0 hc1 n₀ ha (kleinSol c n₀ a z₀) hsol.1) := by
    set K : NNReal := ⟨4 * Real.pi * M₁ * a, by positivity⟩
    refine ⟨hcontr1, LipschitzWith.of_dist_le_mul fun v₁ v₂ => ?_⟩
    rw [dist_eq_norm]
    refine (ContinuousMap.norm_le _ (mul_nonneg K.2 dist_nonneg)).mpr fun t => ?_
    have hF_an : AnalyticOnNhd ℝ kleinF Set.univ := kleinF_analytic
    have hK_an : AnalyticOnNhd ℝ (kleinK c) Set.univ := kleinK_analytic hc0 hc1
    have hθ : Continuous (kleinTheta (kleinRho n₀ a)) :=
      continuous_const.mul (Real.continuous_arctan.comp (Real.continuous_sin.div_const _))
    have hHz_cont : Continuous (fun s => kleinHz c n₀ (kleinSol c n₀ a z₀ s) (kleinTheta (kleinRho n₀ a) s)) := by
      unfold kleinHz
      exact (((continuous_iff_continuousAt.mpr fun x => (hF_an.deriv x (mem_univ _)).continuousAt).comp
          (hsol.1.add (continuous_const.mul hθ))).mul
        ((continuous_iff_continuousAt.mpr fun x => (hK_an x (mem_univ _)).continuousAt).comp
          (hsol.1.add (continuous_const.mul hθ)))).add
        (((continuous_iff_continuousAt.mpr fun x => (hF_an x (mem_univ _)).continuousAt).comp
          (hsol.1.add (continuous_const.mul hθ))).mul
        ((continuous_iff_continuousAt.mpr fun x => (hK_an.deriv x (mem_univ _)).continuousAt).comp
          (hsol.1.add (continuous_const.mul hθ))))
    have hW_cont : Continuous (fun s => a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s)) :=
      continuous_const.mul (continuous_const.div
        (continuous_const.add (Real.continuous_sin.pow 2))
        (fun s => ne_of_gt (kleinD_pos hρ s)))
    have hcont1 := (hW_cont.mul hHz_cont).mul (v₁.continuous.comp kleinClamp_continuous)
    have hcont2 := (hW_cont.mul hHz_cont).mul (v₂.continuous.comp kleinClamp_continuous)
    have hdiff : (kleinVarOp hc0 hc1 n₀ ha (kleinSol c n₀ a z₀) hsol.1 v₁ -
        kleinVarOp hc0 hc1 n₀ ha (kleinSol c n₀ a z₀) hsol.1 v₂) t =
        ∫ s in (0 : ℝ)..(t : ℝ),
          (a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) *
            kleinHz c n₀ (kleinSol c n₀ a z₀ s) (kleinTheta (kleinRho n₀ a) s)) *
            (v₁ (kleinClamp s) - v₂ (kleinClamp s)) := by
      change (1 + ∫ s in (0 : ℝ)..(t : ℝ),
          a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) *
            kleinHz c n₀ (kleinSol c n₀ a z₀ s) (kleinTheta (kleinRho n₀ a) s) * v₁ (kleinClamp s)) -
        (1 + ∫ s in (0 : ℝ)..(t : ℝ),
          a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) *
            kleinHz c n₀ (kleinSol c n₀ a z₀ s) (kleinTheta (kleinRho n₀ a) s) * v₂ (kleinClamp s)) = _
      rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
        (f := fun s => a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) *
            kleinHz c n₀ (kleinSol c n₀ a z₀ s) (kleinTheta (kleinRho n₀ a) s) * v₁ (kleinClamp s))
        (g := fun s => a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) *
            kleinHz c n₀ (kleinSol c n₀ a z₀ s) (kleinTheta (kleinRho n₀ a) s) * v₂ (kleinClamp s))
        (hcont1.intervalIntegrable (μ := MeasureTheory.volume) _ _)
        (hcont2.intervalIntegrable (μ := MeasureTheory.volume) _ _)]
      refine intervalIntegral.integral_congr fun s _ => by ring
    rw [hdiff, Real.norm_eq_abs]
    have hdom_cont : Continuous (fun s => (a * (M₁ * dist v₁ v₂)) *
        (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s)) :=
      continuous_const.mul (continuous_const.div
        (continuous_const.add (Real.continuous_sin.pow 2))
        (fun s => ne_of_gt (kleinD_pos hρ s)))
    calc |∫ s in (0 : ℝ)..(t : ℝ), _|
        ≤ ∫ s in (0 : ℝ)..(t : ℝ),
            |(a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) *
              kleinHz c n₀ (kleinSol c n₀ a z₀ s) (kleinTheta (kleinRho n₀ a) s)) *
              (v₁ (kleinClamp s) - v₂ (kleinClamp s))| :=
          intervalIntegral.abs_integral_le_integral_abs t.2.1
      _ ≤ ∫ s in (0 : ℝ)..(t : ℝ),
            (a * (M₁ * dist v₁ v₂)) * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) := by
          refine intervalIntegral.integral_mono_on t.2.1
            (((hW_cont.mul hHz_cont).mul
              ((v₁.continuous.comp kleinClamp_continuous).sub (v₂.continuous.comp kleinClamp_continuous))).abs.intervalIntegrable
              (μ := MeasureTheory.volume) _ _)
            (hdom_cont.intervalIntegrable (μ := MeasureTheory.volume) _ _) fun s _ => ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg (le_of_lt ha)
            (div_nonneg (by positivity) (le_of_lt (kleinD_pos hρ s))))]
          have hv_le : |v₁ (kleinClamp s) - v₂ (kleinClamp s)| ≤ dist v₁ v₂ := by
            have hd := ContinuousMap.dist_apply_le_dist (f := v₁) (g := v₂) (kleinClamp s)
            rwa [Real.dist_eq] at hd
          have h1 := mul_le_mul (hHz_le (kleinSol c n₀ a z₀ s) (kleinTheta (kleinRho n₀ a) s))
            hv_le (abs_nonneg _) (le_of_lt hM1)
          have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (le_of_lt ha)
            (div_nonneg (show 0 ≤ 2 * kleinRho n₀ a by positivity) (le_of_lt (kleinD_pos hρ s))))
          calc a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) *
                |kleinHz c n₀ (kleinSol c n₀ a z₀ s) (kleinTheta (kleinRho n₀ a) s)| *
                |v₁ (kleinClamp s) - v₂ (kleinClamp s)|
              = a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) *
                (|kleinHz c n₀ (kleinSol c n₀ a z₀ s) (kleinTheta (kleinRho n₀ a) s)| *
                  |v₁ (kleinClamp s) - v₂ (kleinClamp s)|) := by ring
            _ ≤ a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) * (M₁ * dist v₁ v₂) := h2
            _ = (a * (M₁ * dist v₁ v₂)) * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) := by ring
      _ = (a * (M₁ * dist v₁ v₂)) * ∫ s in (0 : ℝ)..(t : ℝ), (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (a * (M₁ * dist v₁ v₂)) * (4 * Real.pi) :=
          mul_le_mul_of_nonneg_left (integral_weight_le_four_pi hρ t.2) (by positivity)
      _ = ↑K * dist v₁ v₂ := by
          change (a * (M₁ * dist v₁ v₂)) * (4 * Real.pi) = (4 * Real.pi * M₁ * a) * dist v₁ v₂
          ring
  obtain ⟨v, hv_fix, _, _⟩ := hvar_cw.exists_fixedPoint (ContinuousMap.const KleinDom 1) (edist_ne_top _ _)
  have hv_eq : ∀ t : KleinDom, v t = 1 + ∫ s in (0 : ℝ)..(t : ℝ),
      a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) *
        kleinHz c n₀ (kleinSol c n₀ a z₀ s) (kleinTheta (kleinRho n₀ a) s) * v (kleinClamp s) :=
    fun t => (congrFun (congrArg DFunLike.coe hv_fix) t).symm
  -- Step 2: Uniform bound `|v t - 1| ≤ 8π M₁ a` (so `‖v‖ ≤ 2`):
  have hv_bound : ∀ t : KleinDom, |v t - 1| ≤ 8 * Real.pi * M₁ * a := by
    have hnorm : ‖v - ContinuousMap.const KleinDom 1‖ ≤ 8 * Real.pi * M₁ * a := by
      have hsub_le : ‖v - ContinuousMap.const KleinDom 1‖ ≤
          (4 * Real.pi * M₁ * a) * (1 + ‖v - ContinuousMap.const KleinDom 1‖) := by
        rw [ContinuousMap.norm_le _ (by positivity)]
        intro t
        change |v t - 1| ≤ _
        rw [hv_eq t, add_sub_cancel_left]
        have hF_an : AnalyticOnNhd ℝ kleinF Set.univ := kleinF_analytic
        have hK_an : AnalyticOnNhd ℝ (kleinK c) Set.univ := kleinK_analytic hc0 hc1
        have hθ : Continuous (kleinTheta (kleinRho n₀ a)) :=
          continuous_const.mul (Real.continuous_arctan.comp (Real.continuous_sin.div_const _))
        have hHz_cont : Continuous (fun s => kleinHz c n₀ (kleinSol c n₀ a z₀ s) (kleinTheta (kleinRho n₀ a) s)) := by
          unfold kleinHz
          exact (((continuous_iff_continuousAt.mpr fun x => (hF_an.deriv x (mem_univ _)).continuousAt).comp
              (hsol.1.add (continuous_const.mul hθ))).mul
            ((continuous_iff_continuousAt.mpr fun x => (hK_an x (mem_univ _)).continuousAt).comp
              (hsol.1.add (continuous_const.mul hθ)))).add
            (((continuous_iff_continuousAt.mpr fun x => (hF_an x (mem_univ _)).continuousAt).comp
              (hsol.1.add (continuous_const.mul hθ))).mul
            ((continuous_iff_continuousAt.mpr fun x => (hK_an.deriv x (mem_univ _)).continuousAt).comp
              (hsol.1.add (continuous_const.mul hθ))))
        have hW_cont : Continuous (fun s => a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s)) :=
          continuous_const.mul (continuous_const.div
            (continuous_const.add (Real.continuous_sin.pow 2))
            (fun s => ne_of_gt (kleinD_pos hρ s)))
        have hdom_cont : Continuous (fun s => (a * (M₁ * (1 + ‖v - ContinuousMap.const KleinDom 1‖))) *
            (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s)) :=
          continuous_const.mul (continuous_const.div
            (continuous_const.add (Real.continuous_sin.pow 2))
            (fun s => ne_of_gt (kleinD_pos hρ s)))
        calc |∫ s in (0 : ℝ)..(t : ℝ), _|
            ≤ ∫ s in (0 : ℝ)..(t : ℝ),
                |a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) *
                  kleinHz c n₀ (kleinSol c n₀ a z₀ s) (kleinTheta (kleinRho n₀ a) s) * v (kleinClamp s)| :=
              intervalIntegral.abs_integral_le_integral_abs t.2.1
          _ ≤ ∫ s in (0 : ℝ)..(t : ℝ),
                (a * (M₁ * (1 + ‖v - ContinuousMap.const KleinDom 1‖))) *
                  (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) := by
              refine intervalIntegral.integral_mono_on t.2.1
                (((hW_cont.mul hHz_cont).mul (v.continuous.comp kleinClamp_continuous)).abs.intervalIntegrable
                  (μ := MeasureTheory.volume) _ _)
                (hdom_cont.intervalIntegrable (μ := MeasureTheory.volume) _ _) fun s _ => ?_
              rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg (le_of_lt ha)
                (div_nonneg (by positivity) (le_of_lt (kleinD_pos hρ s))))]
              have hv_abs : |v (kleinClamp s)| ≤ 1 + ‖v - ContinuousMap.const KleinDom 1‖ := by
                have h1 : |v (kleinClamp s) - 1| ≤ ‖v - ContinuousMap.const KleinDom 1‖ := by
                  have hcoe := ContinuousMap.norm_coe_le_norm (v - ContinuousMap.const KleinDom 1) (kleinClamp s)
                  simpa [Real.norm_eq_abs] using hcoe
                have h2 : |v (kleinClamp s)| ≤ |v (kleinClamp s) - 1| + |1| := by
                  simpa using abs_add_le (v (kleinClamp s) - 1) 1
                rw [abs_one] at h2
                linarith
              have hprod := mul_le_mul (hHz_le (kleinSol c n₀ a z₀ s) (kleinTheta (kleinRho n₀ a) s))
                hv_abs (abs_nonneg _) (le_of_lt hM1)
              have hprod2 := mul_le_mul_of_nonneg_left hprod (mul_nonneg (le_of_lt ha)
                (div_nonneg (show 0 ≤ 2 * kleinRho n₀ a by positivity) (le_of_lt (kleinD_pos hρ s))))
              calc a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) *
                    |kleinHz c n₀ (kleinSol c n₀ a z₀ s) (kleinTheta (kleinRho n₀ a) s)| *
                    |v (kleinClamp s)|
                  = a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) *
                    (|kleinHz c n₀ (kleinSol c n₀ a z₀ s) (kleinTheta (kleinRho n₀ a) s)| *
                      |v (kleinClamp s)|) := by ring
                _ ≤ a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) *
                    (M₁ * (1 + ‖v - ContinuousMap.const KleinDom 1‖)) := hprod2
                _ = (a * (M₁ * (1 + ‖v - ContinuousMap.const KleinDom 1‖))) *
                    (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) := by ring
          _ = (a * (M₁ * (1 + ‖v - ContinuousMap.const KleinDom 1‖))) *
                ∫ s in (0 : ℝ)..(t : ℝ), (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) :=
              intervalIntegral.integral_const_mul _ _
          _ ≤ (a * (M₁ * (1 + ‖v - ContinuousMap.const KleinDom 1‖))) * (4 * Real.pi) :=
              mul_le_mul_of_nonneg_left (integral_weight_le_four_pi hρ t.2) (by positivity)
          _ = (4 * Real.pi * M₁ * a) * (1 + ‖v - ContinuousMap.const KleinDom 1‖) := by ring
      have hexp : (4 * Real.pi * M₁ * a) * (1 + ‖v - ContinuousMap.const KleinDom 1‖) =
          4 * Real.pi * M₁ * a + (4 * Real.pi * M₁ * a) * ‖v - ContinuousMap.const KleinDom 1‖ := by ring
      have h1 : (1 - 4 * Real.pi * M₁ * a) * ‖v - ContinuousMap.const KleinDom 1‖ ≤ 4 * Real.pi * M₁ * a := by
        have hfac : (1 - 4 * Real.pi * M₁ * a) * ‖v - ContinuousMap.const KleinDom 1‖ =
            ‖v - ContinuousMap.const KleinDom 1‖ - (4 * Real.pi * M₁ * a) * ‖v - ContinuousMap.const KleinDom 1‖ := by ring
        linarith
      have h2 : (1 / 2 : ℝ) * ‖v - ContinuousMap.const KleinDom 1‖ ≤
          (1 - 4 * Real.pi * M₁ * a) * ‖v - ContinuousMap.const KleinDom 1‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg (v - ContinuousMap.const KleinDom 1))
      linarith
    intro t
    have hcoe := ContinuousMap.norm_coe_le_norm (v - ContinuousMap.const KleinDom 1) t
    have h1 : |v t - 1| ≤ ‖v - ContinuousMap.const KleinDom 1‖ := by
      simpa [Real.norm_eq_abs] using hcoe
    exact le_trans h1 hnorm
  -- Step 3: Direct `O(|h|)` difference-quotient bound giving `HasDerivAt` for every `t : KleinDom`:
  refine ⟨v, hv_eq, hv_bound, fun t => ?_⟩
  rw [hasDerivAt_iff_tendsto_slope_zero]
  -- Prove `∀ h ≠ 0, |slope h - v t| ≤ 32 * π * a * M₂ * |h|`:
  have hslope_le : ∀ h : ℝ, h ≠ 0 →
      |h⁻¹ • (kleinSol c n₀ a (z₀ + h) t.1 - kleinSol c n₀ a z₀ t.1) - v t| ≤
        32 * Real.pi * a * M₂ * |h| := by
    intro h hh
    have hsolh := kleinSol_spec hc0 hc1 n₀ ha hM1 hH_lip hcontr1 (z₀ + h)
    -- Uniform bound `|z(s; z₀+h) - z(s; z₀)| ≤ 2 |h|` on `[0, 2π]`:
    have hdiff_le : ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi),
        |kleinSol c n₀ a (z₀ + h) s - kleinSol c n₀ a z₀ s| ≤ 2 * |h| := by
      intro s hs
      have hu := kleinSol_unique_on_Icc hc0 hc1 n₀ ha hM1 hH_lip hcontr1
        (by positivity) le_rfl hsolh.1.continuousOn hsol.1.continuousOn
        (fun r hr => by rw [hsolh.2.1]; exact hsolh.2.2.1 r hr)
        (fun r hr => by rw [hsol.2.1]; exact hsol.2.2.1 r hr) s hs
      rw [hsolh.2.1, hsol.2.1, add_sub_cancel_left] at hu
      have hden : (1 / 2 : ℝ) ≤ 1 - 4 * Real.pi * M₁ * a := by linarith
      have hdiv : |h| / (1 - 4 * Real.pi * M₁ * a) ≤ |h| / (1 / 2) :=
        div_le_div_of_nonneg_left (abs_nonneg h) (by norm_num) hden
      linarith
    let q : C(KleinDom, ℝ) :=
      { toFun := fun r => (kleinSol c n₀ a (z₀ + h) r.1 - kleinSol c n₀ a z₀ r.1) / h - v r
        continuous_toFun :=
          (((hsolh.1.comp continuous_subtypeVal).sub (hsol.1.comp continuous_subtypeVal)).div_const h).sub
            v.continuous }
    -- Show `‖q‖ ≤ (1/2) ‖q‖ + 16π a M₂ |h|`, hence `‖q‖ ≤ 32π a M₂ |h|`!
    have hq_le : ‖q‖ ≤ (4 * Real.pi * M₁ * a) * ‖q‖ + 16 * Real.pi * a * M₂ * |h| := by
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro r
      have hcont_h := kleinAngularRHS_continuous_comp hc0 hc1 n₀ ha hsolh.1
      have hcont_0 := kleinAngularRHS_continuous_comp hc0 hc1 n₀ ha hsol.1
      have hF_an : AnalyticOnNhd ℝ kleinF Set.univ := kleinF_analytic
      have hK_an : AnalyticOnNhd ℝ (kleinK c) Set.univ := kleinK_analytic hc0 hc1
      have hθ : Continuous (kleinTheta (kleinRho n₀ a)) :=
        continuous_const.mul (Real.continuous_arctan.comp (Real.continuous_sin.div_const _))
      have hHz_cont : Continuous (fun s => kleinHz c n₀ (kleinSol c n₀ a z₀ s) (kleinTheta (kleinRho n₀ a) s)) := by
        unfold kleinHz
        exact (((continuous_iff_continuousAt.mpr fun x => (hF_an.deriv x (mem_univ _)).continuousAt).comp
            (hsol.1.add (continuous_const.mul hθ))).mul
          ((continuous_iff_continuousAt.mpr fun x => (hK_an x (mem_univ _)).continuousAt).comp
            (hsol.1.add (continuous_const.mul hθ)))).add
          (((continuous_iff_continuousAt.mpr fun x => (hF_an x (mem_univ _)).continuousAt).comp
            (hsol.1.add (continuous_const.mul hθ))).mul
          ((continuous_iff_continuousAt.mpr fun x => (hK_an.deriv x (mem_univ _)).continuousAt).comp
            (hsol.1.add (continuous_const.mul hθ))))
      have hW_cont : Continuous (fun s => a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s)) :=
        continuous_const.mul (continuous_const.div
          (continuous_const.add (Real.continuous_sin.pow 2))
          (fun s => ne_of_gt (kleinD_pos hρ s)))
      have hcont_v := (hW_cont.mul hHz_cont).mul (v.continuous.comp kleinClamp_continuous)
      have hq_int : q r = ∫ s in (0 : ℝ)..(r : ℝ),
          ((kleinAngularRHS c n₀ a s (kleinSol c n₀ a (z₀ + h) s) -
            kleinAngularRHS c n₀ a s (kleinSol c n₀ a z₀ s)) / h -
           a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) *
            kleinHz c n₀ (kleinSol c n₀ a z₀ s) (kleinTheta (kleinRho n₀ a) s) * v (kleinClamp s)) := by
        change (kleinSol c n₀ a (z₀ + h) r.1 - kleinSol c n₀ a z₀ r.1) / h - v r = _
        rw [hsolh.2.2.1 r.1 r.2, hsol.2.2.1 r.1 r.2, hv_eq r]
        have h1 : ((z₀ + h + ∫ s in (0 : ℝ)..r.1, kleinAngularRHS c n₀ a s (kleinSol c n₀ a (z₀ + h) s)) -
            (z₀ + ∫ s in (0 : ℝ)..r.1, kleinAngularRHS c n₀ a s (kleinSol c n₀ a z₀ s))) / h -
            (1 + ∫ s in (0 : ℝ)..r.1,
              a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) *
                kleinHz c n₀ (kleinSol c n₀ a z₀ s) (kleinTheta (kleinRho n₀ a) s) * v (kleinClamp s)) =
            ((∫ s in (0 : ℝ)..r.1, kleinAngularRHS c n₀ a s (kleinSol c n₀ a (z₀ + h) s)) -
             (∫ s in (0 : ℝ)..r.1, kleinAngularRHS c n₀ a s (kleinSol c n₀ a z₀ s))) / h -
            ∫ s in (0 : ℝ)..r.1,
              a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) *
                kleinHz c n₀ (kleinSol c n₀ a z₀ s) (kleinTheta (kleinRho n₀ a) s) * v (kleinClamp s) := by
          field_simp [hh]; ring
        have hsub1 := intervalIntegral.integral_sub
          (f := fun s => kleinAngularRHS c n₀ a s (kleinSol c n₀ a (z₀ + h) s))
          (g := fun s => kleinAngularRHS c n₀ a s (kleinSol c n₀ a z₀ s))
          (a := 0) (b := r.1)
          (hcont_h.intervalIntegrable (μ := MeasureTheory.volume) _ _)
          (hcont_0.intervalIntegrable (μ := MeasureTheory.volume) _ _)
        have hsub2 := intervalIntegral.integral_sub
          (f := fun s => (kleinAngularRHS c n₀ a s (kleinSol c n₀ a (z₀ + h) s) -
            kleinAngularRHS c n₀ a s (kleinSol c n₀ a z₀ s)) / h)
          (g := fun s => a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) *
            kleinHz c n₀ (kleinSol c n₀ a z₀ s) (kleinTheta (kleinRho n₀ a) s) * v (kleinClamp s))
          (a := 0) (b := r.1)
          (((hcont_h.sub hcont_0).div_const h).intervalIntegrable (μ := MeasureTheory.volume) _ _)
          (hcont_v.intervalIntegrable (μ := MeasureTheory.volume) _ _)
        rw [h1, ← hsub1, ← intervalIntegral.integral_div, ← hsub2]
      rw [hq_int, Real.norm_eq_abs]
      have hdom_cont : Continuous (fun s => (a * (M₁ * ‖q‖ + 4 * M₂ * |h|)) *
          (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s)) :=
        continuous_const.mul (continuous_const.div
          (continuous_const.add (Real.continuous_sin.pow 2))
          (fun s => ne_of_gt (kleinD_pos hρ s)))
      calc |∫ s in (0 : ℝ)..(r : ℝ), _|
          ≤ ∫ s in (0 : ℝ)..(r : ℝ),
              |(kleinAngularRHS c n₀ a s (kleinSol c n₀ a (z₀ + h) s) -
                kleinAngularRHS c n₀ a s (kleinSol c n₀ a z₀ s)) / h -
               a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) *
                kleinHz c n₀ (kleinSol c n₀ a z₀ s) (kleinTheta (kleinRho n₀ a) s) * v (kleinClamp s)| :=
            intervalIntegral.abs_integral_le_integral_abs r.2.1
        _ ≤ ∫ s in (0 : ℝ)..(r : ℝ),
              (a * (M₁ * ‖q‖ + 4 * M₂ * |h|)) * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) := by
            refine intervalIntegral.integral_mono_on r.2.1
              ((((hcont_h.sub hcont_0).div_const h).sub hcont_v).abs.intervalIntegrable
                (μ := MeasureTheory.volume) _ _)
              (hdom_cont.intervalIntegrable (μ := MeasureTheory.volume) _ _) fun s hs => ?_
            have hs_mem : s ∈ Icc (0 : ℝ) (2 * Real.pi) := ⟨hs.1, le_trans hs.2 r.2.2⟩
            set z1 := kleinSol c n₀ a z₀ s
            set z2 := kleinSol c n₀ a (z₀ + h) s
            set u := kleinTheta (kleinRho n₀ a) s
            -- Apply MVT to `w ↦ kleinH c n₀ w u` between `z1` and `z2`:
            have hmvt : ∃ ξ : ℝ, |ξ - z1| ≤ |z2 - z1| ∧
                kleinH c n₀ z2 u - kleinH c n₀ z1 u = kleinHz c n₀ ξ u * (z2 - z1) := by
              rcases lt_trichotomy z1 z2 with hlt | heq | hgt
              · obtain ⟨ξ, hξ, hder⟩ := exists_deriv_eq_slope (fun w => kleinH c n₀ w u) hlt
                  (continuous_iff_continuousAt.mpr fun w =>
                    (kleinH_hasDerivAt_z hc0 hc1 n₀ w u).continuousAt).continuousOn
                  (fun w _ => (kleinH_hasDerivAt_z hc0 hc1 n₀ w u).differentiableAt.differentiableWithinAt)
                rw [(kleinH_hasDerivAt_z hc0 hc1 n₀ ξ u).deriv] at hder
                refine ⟨ξ, ?_, ?_⟩
                · rw [abs_of_pos (sub_pos.mpr hξ.1), abs_of_pos (sub_pos.mpr hlt)]; linarith [hξ.2]
                · rw [hder, div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hlt))]
              · exact ⟨z1, by simp [heq], by simp [heq]⟩
              · obtain ⟨ξ, hξ, hder⟩ := exists_deriv_eq_slope (fun w => kleinH c n₀ w u) hgt
                  (continuous_iff_continuousAt.mpr fun w =>
                    (kleinH_hasDerivAt_z hc0 hc1 n₀ w u).continuousAt).continuousOn
                  (fun w _ => (kleinH_hasDerivAt_z hc0 hc1 n₀ w u).differentiableAt.differentiableWithinAt)
                rw [(kleinH_hasDerivAt_z hc0 hc1 n₀ ξ u).deriv] at hder
                refine ⟨ξ, ?_, ?_⟩
                · rw [abs_of_neg (sub_neg.mpr hξ.2), abs_of_neg (sub_neg.mpr hgt)]; linarith [hξ.1]
                · have hne : z1 - z2 ≠ 0 := ne_of_gt (sub_pos.mpr hgt)
                  have := (eq_div_iff hne).mp hder
                  linarith
            obtain ⟨ξ, hξ_dist, hξ_eq⟩ := hmvt
            have hW_nn : 0 ≤ a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) :=
              mul_nonneg (le_of_lt ha) (div_nonneg (by positivity) (le_of_lt (kleinD_pos hρ s)))
            have hfact : (kleinAngularRHS c n₀ a s z2 - kleinAngularRHS c n₀ a s z1) / h -
                a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) * kleinHz c n₀ z1 u * v (kleinClamp s) =
                (a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s)) *
                  (kleinHz c n₀ z1 u * ((z2 - z1) / h - v (kleinClamp s)) +
                   (kleinHz c n₀ ξ u - kleinHz c n₀ z1 u) * ((z2 - z1) / h)) := by
              unfold kleinAngularRHS
              change (a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) * kleinH c n₀ z2 u -
                  a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) * kleinH c n₀ z1 u) / h -
                a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) * kleinHz c n₀ z1 u * v (kleinClamp s) = _
              have : kleinH c n₀ z2 u - kleinH c n₀ z1 u = kleinHz c n₀ ξ u * (z2 - z1) := hξ_eq
              have hsub : a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) * kleinH c n₀ z2 u -
                  a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) * kleinH c n₀ z1 u =
                  a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) * (kleinHz c n₀ ξ u * (z2 - z1)) := by
                rw [← mul_sub, this]
              rw [hsub]; field_simp [hh]; ring
            rw [hfact, abs_mul, abs_of_nonneg hW_nn]
            have hcl : kleinClamp s = ⟨s, hs_mem⟩ := Subtype.ext (kleinClamp_eq_of_mem hs_mem)
            have hq_s : |(z2 - z1) / h - v (kleinClamp s)| ≤ ‖q‖ := by
              rw [hcl]
              simpa [q, z1, z2, Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm q ⟨s, hs_mem⟩
            have hdz_le : |z2 - z1| ≤ 2 * |h| := hdiff_le s hs_mem
            have hdz_div : |(z2 - z1) / h| ≤ 2 := by
              rw [abs_div, div_le_iff₀ (abs_pos.mpr hh)]; exact hdz_le
            have hHz_diff : |kleinHz c n₀ ξ u - kleinHz c n₀ z1 u| ≤ 2 * M₂ * |h| :=
              le_trans (hHz_lip ξ z1 u) (by nlinarith [hξ_dist, hdz_le, hM2])
            have hinner : |kleinHz c n₀ z1 u * ((z2 - z1) / h - v (kleinClamp s)) +
                (kleinHz c n₀ ξ u - kleinHz c n₀ z1 u) * ((z2 - z1) / h)| ≤
                M₁ * ‖q‖ + 4 * M₂ * |h| := by
              have htri := abs_add_le
                (kleinHz c n₀ z1 u * ((z2 - z1) / h - v (kleinClamp s)))
                ((kleinHz c n₀ ξ u - kleinHz c n₀ z1 u) * ((z2 - z1) / h))
              rw [abs_mul, abs_mul] at htri
              have hb1 := mul_le_mul (hHz_le z1 u) hq_s (abs_nonneg _) (le_of_lt hM1)
              have hb2 := mul_le_mul hHz_diff hdz_div (abs_nonneg _) (by positivity)
              linarith
            have hmul := mul_le_mul_of_nonneg_left hinner hW_nn
            calc a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) *
                  |kleinHz c n₀ z1 u * ((z2 - z1) / h - v (kleinClamp s)) +
                    (kleinHz c n₀ ξ u - kleinHz c n₀ z1 u) * ((z2 - z1) / h)|
                ≤ a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) * (M₁ * ‖q‖ + 4 * M₂ * |h|) := hmul
              _ = (a * (M₁ * ‖q‖ + 4 * M₂ * |h|)) * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) := by ring
        _ = (a * (M₁ * ‖q‖ + 4 * M₂ * |h|)) *
              ∫ s in (0 : ℝ)..(r : ℝ), (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ (a * (M₁ * ‖q‖ + 4 * M₂ * |h|)) * (4 * Real.pi) :=
            mul_le_mul_of_nonneg_left (integral_weight_le_four_pi hρ r.2) (by positivity)
        _ = (4 * Real.pi * M₁ * a) * ‖q‖ + 16 * Real.pi * a * M₂ * |h| := by ring
    have hq_bound : ‖q‖ ≤ 32 * Real.pi * a * M₂ * |h| := by
      have h1 : (1 - 4 * Real.pi * M₁ * a) * ‖q‖ ≤ 16 * Real.pi * a * M₂ * |h| := by linarith
      have h2 : (1 / 2 : ℝ) * ‖q‖ ≤ (1 - 4 * Real.pi * M₁ * a) * ‖q‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg q)
      linarith
    have hqt : |q t| ≤ ‖q‖ := by
      have hcoe := ContinuousMap.norm_coe_le_norm q t
      simpa [Real.norm_eq_abs] using hcoe
    have hsmul : h⁻¹ • (kleinSol c n₀ a (z₀ + h) t.1 - kleinSol c n₀ a z₀ t.1) - v t = q t := by
      dsimp only [q]; rw [smul_eq_mul, inv_mul_eq_div]; rfl
    rw [hsmul]
    exact le_trans hqt hq_bound
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨ε / (32 * Real.pi * a * M₂ + 1), by positivity, fun h hh hne => ?_⟩
  rw [Real.dist_eq, sub_zero] at hh
  rw [Real.dist_eq]
  have h1 := hslope_le h hne
  have hpos : 0 < 32 * Real.pi * a * M₂ + 1 := by positivity
  have h2 : 32 * Real.pi * a * M₂ * |h| < ε := by
    have hlt := (lt_div_iff₀ hpos).mp hh
    have hle : 32 * Real.pi * a * M₂ * |h| ≤ (32 * Real.pi * a * M₂ + 1) * |h| := by
      have : (32 * Real.pi * a * M₂ + 1) * |h| = 32 * Real.pi * a * M₂ * |h| + |h| := by ring
      linarith [abs_nonneg h]
    linarith
  linarith

/-- Derivative of the resonance integral `z ↦ 2 * ∫_{-π}^{π} H(z, u) du` equals
`2 * ∫_{-π}^{π} H_z(z, u) du`. -/
lemma klein_resonance_integral_deriv {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (n₀ : ℕ) (z : ℝ) :
    HasDerivAt (fun w => 2 * ∫ u in (-Real.pi)..Real.pi, kleinH c n₀ w u)
      (2 * ∫ u in (-Real.pi)..Real.pi, kleinHz c n₀ z u) z := by
  obtain ⟨_, M₁, M₂, _, hM1, hM2, _, hHz_le, _, hHz_lip⟩ := kleinH_uniform_bounds hc0 hc1 n₀
  have hH_cont : ∀ w, Continuous (fun u => kleinH c n₀ w u) := fun w => by
    unfold kleinH
    have hF := continuous_iff_continuousAt.mpr fun x => (kleinF_analytic x (mem_univ _)).continuousAt
    have hK := continuous_iff_continuousAt.mpr fun x => (kleinK_analytic hc0 hc1 x (mem_univ _)).continuousAt
    exact (hF.comp (continuous_const.add (continuous_const.mul continuous_id))).mul
      (hK.comp (continuous_const.add (continuous_const.mul continuous_id)))
  have hHz_cont : Continuous (fun u => kleinHz c n₀ z u) := by
    unfold kleinHz
    have hF := continuous_iff_continuousAt.mpr fun x => (kleinF_analytic x (mem_univ _)).continuousAt
    have hF1 := continuous_iff_continuousAt.mpr fun x => (kleinF_analytic.deriv x (mem_univ _)).continuousAt
    have hK := continuous_iff_continuousAt.mpr fun x => (kleinK_analytic hc0 hc1 x (mem_univ _)).continuousAt
    have hK1 := continuous_iff_continuousAt.mpr fun x => ((kleinK_analytic hc0 hc1).deriv x (mem_univ _)).continuousAt
    exact ((hF1.comp (continuous_const.add (continuous_const.mul continuous_id))).mul
        (hK.comp (continuous_const.add (continuous_const.mul continuous_id)))).add
      ((hF.comp (continuous_const.add (continuous_const.mul continuous_id))).mul
        (hK1.comp (continuous_const.add (continuous_const.mul continuous_id))))
  refine HasDerivAt.const_mul 2 ?_
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
  intro ε hε
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨ε / (2 * Real.pi * M₂ + 1), by positivity, fun h hh hne => ?_⟩
  rw [Real.dist_eq, sub_zero] at hh
  rw [Real.dist_eq, smul_eq_mul, inv_mul_eq_div]
  have hrew : ((∫ u in (-Real.pi)..Real.pi, kleinH c n₀ (z + h) u) -
      ∫ u in (-Real.pi)..Real.pi, kleinH c n₀ z u) / h -
      ∫ u in (-Real.pi)..Real.pi, kleinHz c n₀ z u =
      ∫ u in (-Real.pi)..Real.pi,
        ((kleinH c n₀ (z + h) u - kleinH c n₀ z u) / h - kleinHz c n₀ z u) := by
    have hsub1 := intervalIntegral.integral_sub
      (f := fun u => kleinH c n₀ (z + h) u) (g := fun u => kleinH c n₀ z u)
      (a := -Real.pi) (b := Real.pi)
      ((hH_cont (z + h)).intervalIntegrable (μ := MeasureTheory.volume) _ _)
      ((hH_cont z).intervalIntegrable (μ := MeasureTheory.volume) _ _)
    have hsub2 := intervalIntegral.integral_sub
      (f := fun u => (kleinH c n₀ (z + h) u - kleinH c n₀ z u) / h)
      (g := fun u => kleinHz c n₀ z u)
      (a := -Real.pi) (b := Real.pi)
      ((((hH_cont (z + h)).sub (hH_cont z)).div_const h).intervalIntegrable (μ := MeasureTheory.volume) _ _)
      (hHz_cont.intervalIntegrable (μ := MeasureTheory.volume) _ _)
    rw [← hsub1, ← intervalIntegral.integral_div, ← hsub2]
  rw [hrew]
  have hle : |∫ u in (-Real.pi)..Real.pi,
      ((kleinH c n₀ (z + h) u - kleinH c n₀ z u) / h - kleinHz c n₀ z u)| ≤ 2 * Real.pi * M₂ * |h| := by
    calc |∫ u in (-Real.pi)..Real.pi, _|
        ≤ ∫ u in (-Real.pi)..Real.pi,
            |(kleinH c n₀ (z + h) u - kleinH c n₀ z u) / h - kleinHz c n₀ z u| :=
          intervalIntegral.abs_integral_le_integral_abs (by linarith [Real.pi_pos])
      _ ≤ ∫ _ in (-Real.pi)..Real.pi, (M₂ * |h|) := by
          refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
            (((((hH_cont (z + h)).sub (hH_cont z)).div_const h).sub hHz_cont).abs.intervalIntegrable
              (μ := MeasureTheory.volume) _ _)
            intervalIntegrable_const fun u _ => ?_
          -- Apply MVT on `[z, z + h]` (or `[z + h, z]`):
          rcases lt_or_gt_of_ne hne with hneg | hpos
          · obtain ⟨ξ, hξ, hder⟩ := exists_deriv_eq_slope (fun w => kleinH c n₀ w u)
              (by linarith : z + h < z)
              (continuous_iff_continuousAt.mpr fun w =>
                (kleinH_hasDerivAt_z hc0 hc1 n₀ w u).continuousAt).continuousOn
              (fun w _ => (kleinH_hasDerivAt_z hc0 hc1 n₀ w u).differentiableAt.differentiableWithinAt)
            rw [(kleinH_hasDerivAt_z hc0 hc1 n₀ ξ u).deriv] at hder
            have hq : (kleinH c n₀ (z + h) u - kleinH c n₀ z u) / h = kleinHz c n₀ ξ u := by
              have h1 : z - (z + h) = -h := by ring
              rw [h1] at hder
              rw [hder]; field_simp [hne]; ring
            rw [hq]
            refine le_trans (hHz_lip ξ z u) (mul_le_mul_of_nonneg_left ?_ (le_of_lt hM2))
            rw [abs_of_neg (sub_neg.mpr hξ.2), abs_of_neg hneg]; linarith [hξ.1]
          · obtain ⟨ξ, hξ, hder⟩ := exists_deriv_eq_slope (fun w => kleinH c n₀ w u)
              (by linarith : z < z + h)
              (continuous_iff_continuousAt.mpr fun w =>
                (kleinH_hasDerivAt_z hc0 hc1 n₀ w u).continuousAt).continuousOn
              (fun w _ => (kleinH_hasDerivAt_z hc0 hc1 n₀ w u).differentiableAt.differentiableWithinAt)
            rw [(kleinH_hasDerivAt_z hc0 hc1 n₀ ξ u).deriv] at hder
            have hq : (kleinH c n₀ (z + h) u - kleinH c n₀ z u) / h = kleinHz c n₀ ξ u := by
              have h1 : z + h - z = h := by ring
              rw [h1] at hder; exact hder.symm
            rw [hq]
            refine le_trans (hHz_lip ξ z u) (mul_le_mul_of_nonneg_left ?_ (le_of_lt hM2))
            rw [abs_of_pos (sub_pos.mpr hξ.1), abs_of_pos hpos]; linarith [hξ.2]
      _ = 2 * Real.pi * M₂ * |h| := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hpos : 0 < 2 * Real.pi * M₂ + 1 := by positivity
  have := (lt_div_iff₀ hpos).mp hh
  nlinarith [abs_nonneg h]

/-- **Main §2.1 ODE Theorem (`kleinP_exact_hyperbolic_fixed_points`):**
For every `c ∈ (0, 1)` and `n₀ : ℕ`, there exists `a₀ > 0` such that for all `a ∈ (0, a₀)`:
1. `kleinP c n₀ a` is differentiable, strictly increasing, `2π`-equivariant, and satisfies
   `|kleinP c n₀ a z - z| < π` for all `z`.
2. `kleinR c n₀ a` is strictly decreasing, satisfies `R(z + 2π) = R(z) - 2π`, and
   `kleinR c n₀ a (kleinR c n₀ a z) = kleinP c n₀ a z`.
3. `kleinP c n₀ a` has **exact** `2 * (n₀ + 1)` fixed points in `[0, 2π)`.
4. Every fixed point `z` of `kleinP c n₀ a` is hyperbolic (`0 < deriv (kleinP c n₀ a) z` and
   `deriv (kleinP c n₀ a) z ≠ 1`). -/
theorem kleinP_exact_hyperbolic_fixed_points {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (n₀ : ℕ) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a < a₀ →
      Differentiable ℝ (kleinP c n₀ a) ∧
      StrictMono (kleinP c n₀ a) ∧
      (∀ z, kleinP c n₀ a (z + 2 * Real.pi) = kleinP c n₀ a z + 2 * Real.pi) ∧
      (∀ z, |kleinP c n₀ a z - z| < Real.pi) ∧
      StrictAnti (kleinR c n₀ a) ∧
      (∀ z, kleinR c n₀ a (z + 2 * Real.pi) = kleinR c n₀ a z - 2 * Real.pi) ∧
      (∀ z, kleinR c n₀ a (kleinR c n₀ a z) = kleinP c n₀ a z) ∧
      {z ∈ Ico (0 : ℝ) (2 * Real.pi) | kleinP c n₀ a z = z}.encard = (2 * (n₀ + 1) : ℕ∞) ∧
      (∀ z, kleinP c n₀ a z = z →
        0 < deriv (kleinP c n₀ a) z ∧ deriv (kleinP c n₀ a) z ≠ 1) := by
  obtain ⟨M₀, M₁, M₂, hM0, hM1, hM2, hH_le, hHz_le, hH_lip, hHz_lip⟩ :=
    kleinH_uniform_bounds hc0 hc1 n₀
  set N : ℕ := kleinPrime n₀ + 1
  set Kres : ℝ := 4 * Real.pi * kleinB n₀ * c ^ ((n₀ + 1) * N) / (1 - c ^ 2)
  have h1c2 : 0 < 1 - c ^ 2 := by nlinarith
  have hKres_pos : 0 < Kres := by
    dsimp only [Kres]
    exact div_pos (mul_pos (mul_pos (mul_pos (by positivity) Real.pi_pos) (kleinB_pos n₀))
      (pow_pos hc0 _)) h1c2
  -- Combined explicit `O(a)` error constant for the `C¹` convergence of `g(z) = -(P(z) - z) / (a * Kres)`:
  set C0 : ℝ := (8 + 4 * Real.pi) * M₀ + 16 * Real.pi ^ 2 * M₀ * M₁
  set C1 : ℝ := (8 + 4 * Real.pi) * M₁ + 32 * Real.pi ^ 2 * M₁ ^ 2 + 32 * Real.pi ^ 2 * M₀ * M₂
  have hC0_pos : 0 < C0 := by positivity
  have hC1_pos : 0 < C1 := by positivity
  set a₀ := min (min (1 / (16 * Real.pi * M₁)) (1 / (8 * M₀)))
      (Kres / (16 * (C0 + C1)))
  have ha0_pos : 0 < a₀ := by
    dsimp only [a₀]
    exact lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  refine ⟨a₀, ha0_pos, fun a ha ha_lt => ?_⟩
  have hcontr : 4 * Real.pi * M₁ * a < 1 / 2 := by
    have h1 : a < 1 / (16 * Real.pi * M₁) :=
      lt_of_lt_of_le ha_lt (le_trans (min_le_left _ _) (min_le_left _ _))
    have := (lt_div_iff₀ (by positivity : 0 < 16 * Real.pi * M₁)).mp h1
    linarith
  have hcontr1 : 4 * Real.pi * M₁ * a < 1 := by linarith
  have hdev_lt_pi : 4 * Real.pi * M₀ * a < Real.pi := by
    have h1 : a < 1 / (8 * M₀) :=
      lt_of_lt_of_le ha_lt (le_trans (min_le_left _ _) (min_le_right _ _))
    have := (lt_div_iff₀ (by positivity : 0 < 8 * M₀)).mp h1
    nlinarith [Real.pi_pos]
  have herr_small : (C0 + C1) * a / Kres < 1 / 8 := by
    have h1 : a < Kres / (16 * (C0 + C1)) := lt_of_lt_of_le ha_lt (min_le_right _ _)
    have h2 := (lt_div_iff₀ (by positivity : 0 < 16 * (C0 + C1))).mp h1
    rw [div_lt_iff₀ hKres_pos]
    linarith
  have hρ := kleinRho_pos n₀ ha
  have hρ_le := kleinRho_le_a n₀ ha
  -- Differentiability and positive derivative of `kleinQ` and `kleinP`:
  have hvar_all : ∀ z₀ : ℝ, ∃ v : C(KleinDom, ℝ),
      (∀ t : KleinDom, v t = 1 + ∫ s in (0 : ℝ)..(t : ℝ),
        a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) *
          kleinHz c n₀ (kleinSol c n₀ a z₀ s) (kleinTheta (kleinRho n₀ a) s) * v (kleinClamp s)) ∧
      (∀ t : KleinDom, |v t - 1| ≤ 8 * Real.pi * M₁ * a) ∧
      ∀ t : KleinDom, HasDerivAt (fun w => kleinSol c n₀ a w t.1) (v t) z₀ :=
    fun z₀ => kleinSol_hasDerivAt_z0 hc0 hc1 n₀ ha hM1 hM2 hHz_le hH_lip hHz_lip hcontr z₀
  have hQ_pos_deriv : ∀ z₀ : ℝ, 0 < deriv (kleinQ c n₀ a) z₀ ∧ DifferentiableAt ℝ (kleinQ c n₀ a) z₀ := by
    intro z₀
    obtain ⟨v, _, hvb, hvd⟩ := hvar_all z₀
    let tπ : KleinDom := ⟨Real.pi, ⟨le_of_lt Real.pi_pos, by linarith [Real.pi_pos]⟩⟩
    have hd : HasDerivAt (kleinQ c n₀ a) (v tπ) z₀ := hvd tπ
    have h1 : |v tπ - 1| ≤ 8 * Real.pi * M₁ * a := hvb tπ
    have hpos : 0 < v tπ := by
      have := (abs_le.mp h1).1
      have : 8 * Real.pi * M₁ * a < 1 := by
        have h2 : a < 1 / (16 * Real.pi * M₁) :=
          lt_of_lt_of_le ha_lt (le_trans (min_le_left _ _) (min_le_left _ _))
        have := (lt_div_iff₀ (by positivity : 0 < 16 * Real.pi * M₁)).mp h2
        linarith
      linarith
    exact ⟨by rwa [hd.deriv], hd.differentiableAt⟩
  have hP_pos_deriv : ∀ z₀ : ℝ, 0 < deriv (kleinP c n₀ a) z₀ ∧ DifferentiableAt ℝ (kleinP c n₀ a) z₀ := by
    intro z₀
    obtain ⟨v, _, hvb, hvd⟩ := hvar_all z₀
    let t2π : KleinDom := ⟨2 * Real.pi, ⟨by positivity, le_rfl⟩⟩
    have hd : HasDerivAt (kleinP c n₀ a) (v t2π) z₀ := hvd t2π
    have h1 : |v t2π - 1| ≤ 8 * Real.pi * M₁ * a := hvb t2π
    have hpos : 0 < v t2π := by
      have := (abs_le.mp h1).1
      have : 8 * Real.pi * M₁ * a < 1 := by
        have h2 : a < 1 / (16 * Real.pi * M₁) :=
          lt_of_lt_of_le ha_lt (le_trans (min_le_left _ _) (min_le_left _ _))
        have := (lt_div_iff₀ (by positivity : 0 < 16 * Real.pi * M₁)).mp h2
        linarith
      linarith
    exact ⟨by rwa [hd.deriv], hd.differentiableAt⟩
  have hP_diff : Differentiable ℝ (kleinP c n₀ a) := fun z => (hP_pos_deriv z).2
  have hQ_diff : Differentiable ℝ (kleinQ c n₀ a) := fun z => (hQ_pos_deriv z).2
  have hP_mono : StrictMono (kleinP c n₀ a) :=
    strictMono_of_deriv_pos fun z => (hP_pos_deriv z).1
  have hQ_mono : StrictMono (kleinQ c n₀ a) :=
    strictMono_of_deriv_pos fun z => (hQ_pos_deriv z).1
  have hR_anti : StrictAnti (kleinR c n₀ a) := fun z₁ z₂ hlt => by
    unfold kleinR; linarith [hQ_mono hlt]
  have hP_per := kleinP_add_two_pi hc0 hc1 n₀ ha hM1 hH_lip hcontr1
  have hR_per := kleinR_add_two_pi hc0 hc1 n₀ ha hM1 hH_lip hcontr1
  have hRR := kleinR_comp_kleinR hc0 hc1 n₀ ha hM1 hH_lip hcontr1
  have hP_dev : ∀ z, |kleinP c n₀ a z - z| < Real.pi := fun z =>
    lt_of_le_of_lt (kleinSol_sub_le hc0 hc1 n₀ ha hM0 hM1 hH_le hH_lip hcontr1 z ⟨by positivity, le_rfl⟩)
      hdev_lt_pi
  -- Apply `exact_two_n_simple_zeros` to `g(z) := -(kleinP c n₀ a z - z) / (a * Kres)`:
  let g : ℝ → ℝ := fun z => -(kleinP c n₀ a z - z) / (a * Kres)
  have hg_diff : Differentiable ℝ g :=
    ((hP_diff.sub differentiable_id).neg).div_const (a * Kres)
  have hg_per : ∀ z, g (z + 2 * Real.pi) = g z := fun z => by
    dsimp only [g]; rw [hP_per z]; ring
  have hg_deriv : ∀ z, deriv g z = -(deriv (kleinP c n₀ a) z - 1) / (a * Kres) := fun z => by
    have hd : HasDerivAt g (-(deriv (kleinP c n₀ a) z - 1) / (a * Kres)) z :=
      ((((hP_diff z).hasDerivAt.sub (hasDerivAt_id z)).neg).div_const (a * Kres))
    exact hd.deriv
  have hg_close : ∀ z : ℝ,
      |g z - (Real.sin (((n₀ + 1 : ℕ) : ℝ) * z) + kleinErr c n₀ z)| +
      |deriv g z - (((n₀ + 1 : ℕ) : ℝ) * Real.cos (((n₀ + 1 : ℕ) : ℝ) * z) +
        deriv (kleinErr c n₀) z)| / ((n₀ + 1 : ℕ) : ℝ) < 1 / 8 := by
    intro z
    have hsol := kleinSol_spec hc0 hc1 n₀ ha hM1 hH_lip hcontr1 z
    obtain ⟨v, hv_eq, hv_bound, hv_deriv⟩ := hvar_all z
    let t2π : KleinDom := ⟨2 * Real.pi, ⟨by positivity, le_rfl⟩⟩
    have hP_deriv_eq : deriv (kleinP c n₀ a) z = v t2π := (hv_deriv t2π).deriv
    -- Resonance integral values for `H` and `H_z`:
    have hres0 : 2 * ∫ u in (-Real.pi)..Real.pi, kleinH c n₀ z u =
        -Kres * (Real.sin (((n₀ + 1 : ℕ) : ℝ) * z) + kleinErr c n₀ z) := by
      have h := klein_resonance_integral hc0 hc1 n₀ z
      dsimp only [Kres, N]; linarith
    have hres1 : 2 * ∫ u in (-Real.pi)..Real.pi, kleinHz c n₀ z u =
        -Kres * (((n₀ + 1 : ℕ) : ℝ) * Real.cos (((n₀ + 1 : ℕ) : ℝ) * z) +
          deriv (kleinErr c n₀) z) := by
      have hd1 := klein_resonance_integral_deriv hc0 hc1 n₀ z
      have hfun_eq : (fun w => 2 * ∫ u in (-Real.pi)..Real.pi, kleinH c n₀ w u) =
          fun w => -Kres * (Real.sin (((n₀ + 1 : ℕ) : ℝ) * w) + kleinErr c n₀ w) := by
        funext w
        have h := klein_resonance_integral hc0 hc1 n₀ w
        dsimp only [Kres, N]; linarith
      have hd_sin : HasDerivAt (fun w => Real.sin (((n₀ + 1 : ℕ) : ℝ) * w))
          (((n₀ + 1 : ℕ) : ℝ) * Real.cos (((n₀ + 1 : ℕ) : ℝ) * z)) z := by
        have hlin : HasDerivAt (fun w : ℝ => ((n₀ + 1 : ℕ) : ℝ) * w) (((n₀ + 1 : ℕ) : ℝ) * 1) z :=
          (hasDerivAt_id z).const_mul (((n₀ + 1 : ℕ) : ℝ))
        have hcomp : HasDerivAt (fun w => Real.sin (((n₀ + 1 : ℕ) : ℝ) * w))
            (Real.cos (((n₀ + 1 : ℕ) : ℝ) * z) * (((n₀ + 1 : ℕ) : ℝ) * 1)) z := by
          simpa [Function.comp_def] using (Real.hasDerivAt_sin (((n₀ + 1 : ℕ) : ℝ) * z)).comp z hlin
        convert hcomp using 1; ring
      have hd_err : HasDerivAt (kleinErr c n₀) (deriv (kleinErr c n₀) z) z :=
        ((kleinErr_norm_and_deriv_bound hc0 hc1 n₀).2 z).hasDerivAt
      have hd2 := (hd_sin.add hd_err).const_mul (-Kres)
      rw [hfun_eq] at hd1
      exact hd1.unique hd2
    -- C⁰ estimate `|(P z - z) / a - 2 ∫ H(z, u) du| ≤ C0 * a`:
    have hC0_est : |(kleinP c n₀ a z - z) / a - 2 * ∫ u in (-Real.pi)..Real.pi, kleinH c n₀ z u| ≤ C0 * a := by
      have hP_int : (kleinP c n₀ a z - z) / a =
          ∫ t in (0 : ℝ)..(2 * Real.pi),
            (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) t) *
              kleinH c n₀ (kleinSol c n₀ a z t) (kleinTheta (kleinRho n₀ a) t) := by
        dsimp only [kleinP]
        rw [hsol.2.2.1 (2 * Real.pi) ⟨by positivity, le_rfl⟩, add_sub_cancel_left]
        have hpull : (fun t => kleinAngularRHS c n₀ a t (kleinSol c n₀ a z t)) =
            fun t => a * ((2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) t) *
              kleinH c n₀ (kleinSol c n₀ a z t) (kleinTheta (kleinRho n₀ a) t)) := by
          funext t; unfold kleinAngularRHS; ring
        rw [hpull, intervalIntegral.integral_const_mul, mul_div_cancel_left₀ _ (ne_of_gt ha)]
      have hH_cont_u : Continuous (fun u => kleinH c n₀ z u) := by
        unfold kleinH
        have hF := continuous_iff_continuousAt.mpr fun x => (kleinF_analytic x (mem_univ _)).continuousAt
        have hK := continuous_iff_continuousAt.mpr fun x => (kleinK_analytic hc0 hc1 x (mem_univ _)).continuousAt
        exact (hF.comp (continuous_const.add (continuous_const.mul continuous_id))).mul
          (hK.comp (continuous_const.add (continuous_const.mul continuous_id)))
      have hpart1 := integral_weight_comp_full_turn hρ (le_of_lt hM0) hH_cont_u (fun u => hH_le z u)
      have hθ_cont : Continuous (kleinTheta (kleinRho n₀ a)) :=
        continuous_const.mul (Real.continuous_arctan.comp (Real.continuous_sin.div_const _))
      have hW_cont : Continuous (fun t => 2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) t) :=
        continuous_const.div (continuous_const.add (Real.continuous_sin.pow 2))
          (fun t => ne_of_gt (kleinD_pos hρ t))
      have hF_cont : Continuous kleinF :=
        continuous_iff_continuousAt.mpr fun x => (kleinF_analytic x (mem_univ _)).continuousAt
      have hK_cont : Continuous (kleinK c) :=
        continuous_iff_continuousAt.mpr fun x => (kleinK_analytic hc0 hc1 x (mem_univ _)).continuousAt
      have hHsol_cont : Continuous (fun t => kleinH c n₀ (kleinSol c n₀ a z t) (kleinTheta (kleinRho n₀ a) t)) := by
        unfold kleinH
        exact (hF_cont.comp (hsol.1.add (continuous_const.mul hθ_cont))).mul
          (hK_cont.comp (hsol.1.add (continuous_const.mul hθ_cont)))
      have hpart2 : |(∫ t in (0 : ℝ)..(2 * Real.pi),
            (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) t) *
              kleinH c n₀ (kleinSol c n₀ a z t) (kleinTheta (kleinRho n₀ a) t)) -
          ∫ t in (0 : ℝ)..(2 * Real.pi),
            (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) t) *
              kleinH c n₀ z (kleinTheta (kleinRho n₀ a) t)| ≤ 16 * Real.pi ^ 2 * M₀ * M₁ * a := by
        have hsub := intervalIntegral.integral_sub
          (f := fun t => (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) t) *
            kleinH c n₀ (kleinSol c n₀ a z t) (kleinTheta (kleinRho n₀ a) t))
          (g := fun t => (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) t) *
            kleinH c n₀ z (kleinTheta (kleinRho n₀ a) t))
          (a := 0) (b := 2 * Real.pi)
          ((hW_cont.mul hHsol_cont).intervalIntegrable (μ := MeasureTheory.volume) _ _)
          ((hW_cont.mul (hH_cont_u.comp hθ_cont)).intervalIntegrable (μ := MeasureTheory.volume) _ _)
        rw [← hsub]
        calc |∫ t in (0 : ℝ)..(2 * Real.pi), _|
            ≤ ∫ t in (0 : ℝ)..(2 * Real.pi),
                |(2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) t) *
                  kleinH c n₀ (kleinSol c n₀ a z t) (kleinTheta (kleinRho n₀ a) t) -
                 (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) t) *
                  kleinH c n₀ z (kleinTheta (kleinRho n₀ a) t)| :=
              intervalIntegral.abs_integral_le_integral_abs (by positivity)
          _ ≤ ∫ t in (0 : ℝ)..(2 * Real.pi),
                (4 * Real.pi * M₀ * M₁ * a) * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) t) := by
              refine intervalIntegral.integral_mono_on (by positivity)
                (((hW_cont.mul hHsol_cont).sub (hW_cont.mul (hH_cont_u.comp hθ_cont))).abs.intervalIntegrable
                  (μ := MeasureTheory.volume) _ _)
                ((continuous_const.mul hW_cont).intervalIntegrable (μ := MeasureTheory.volume) _ _)
                fun t ht => ?_
              rw [← mul_sub, abs_mul, abs_of_nonneg (div_nonneg (by positivity) (le_of_lt (kleinD_pos hρ t)))]
              have hd := le_trans (hH_lip (kleinSol c n₀ a z t) z (kleinTheta (kleinRho n₀ a) t))
                (mul_le_mul_of_nonneg_left (kleinSol_sub_le hc0 hc1 n₀ ha hM0 hM1 hH_le hH_lip hcontr1 z ht)
                  (le_of_lt hM1))
              have hmul := mul_le_mul_of_nonneg_left hd
                (div_nonneg (show 0 ≤ 2 * kleinRho n₀ a by positivity) (le_of_lt (kleinD_pos hρ t)))
              calc 2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) t *
                    |kleinH c n₀ (kleinSol c n₀ a z t) (kleinTheta (kleinRho n₀ a) t) -
                      kleinH c n₀ z (kleinTheta (kleinRho n₀ a) t)|
                  ≤ 2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) t * (M₁ * (4 * Real.pi * M₀ * a)) := hmul
                _ = (4 * Real.pi * M₀ * M₁ * a) * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) t) := by ring
          _ = (4 * Real.pi * M₀ * M₁ * a) * ∫ t in (0 : ℝ)..(2 * Real.pi), (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) t) :=
              intervalIntegral.integral_const_mul _ _
          _ ≤ (4 * Real.pi * M₀ * M₁ * a) * (4 * Real.pi) :=
              mul_le_mul_of_nonneg_left (integral_weight_full_turn hρ) (by positivity)
          _ = 16 * Real.pi ^ 2 * M₀ * M₁ * a := by ring
      rw [hP_int]
      have htri := abs_add_le
        ((∫ t in (0 : ℝ)..(2 * Real.pi), (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) t) *
            kleinH c n₀ (kleinSol c n₀ a z t) (kleinTheta (kleinRho n₀ a) t)) -
         ∫ t in (0 : ℝ)..(2 * Real.pi), (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) t) *
            kleinH c n₀ z (kleinTheta (kleinRho n₀ a) t))
        ((∫ t in (0 : ℝ)..(2 * Real.pi), (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) t) *
            kleinH c n₀ z (kleinTheta (kleinRho n₀ a) t)) -
         2 * ∫ u in (-Real.pi)..Real.pi, kleinH c n₀ z u)
      have hsimp : ∀ x y w : ℝ, (x - y) + (y - w) = x - w := fun _ _ _ => by ring
      rw [hsimp] at htri
      have hρM0 : (8 + 4 * Real.pi) * kleinRho n₀ a * M₀ ≤ (8 + 4 * Real.pi) * M₀ * a := by
        have hpos : 0 ≤ (8 + 4 * Real.pi) * M₀ := by positivity
        calc (8 + 4 * Real.pi) * kleinRho n₀ a * M₀
            = (8 + 4 * Real.pi) * M₀ * kleinRho n₀ a := by ring
          _ ≤ (8 + 4 * Real.pi) * M₀ * a := mul_le_mul_of_nonneg_left hρ_le hpos
      dsimp only [C0]; linarith
    -- C¹ estimate `|(P' z - 1) / a - 2 ∫ H_z(z, u) du| ≤ C1 * a`:
    have hC1_est : |(deriv (kleinP c n₀ a) z - 1) / a - 2 * ∫ u in (-Real.pi)..Real.pi, kleinHz c n₀ z u| ≤ C1 * a := by
      have hP'_int : (deriv (kleinP c n₀ a) z - 1) / a =
          ∫ t in (0 : ℝ)..(2 * Real.pi),
            (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) t) *
              (kleinHz c n₀ (kleinSol c n₀ a z t) (kleinTheta (kleinRho n₀ a) t) * v (kleinClamp t)) := by
        rw [hP_deriv_eq, hv_eq t2π, add_sub_cancel_left]
        have hpull : (fun t => a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) t) *
              kleinHz c n₀ (kleinSol c n₀ a z t) (kleinTheta (kleinRho n₀ a) t) * v (kleinClamp t)) =
            fun t => a * ((2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) t) *
              (kleinHz c n₀ (kleinSol c n₀ a z t) (kleinTheta (kleinRho n₀ a) t) * v (kleinClamp t))) := by
          funext t; ring
        change (∫ t in (0 : ℝ)..(2 * Real.pi), _) / a = _
        rw [hpull, intervalIntegral.integral_const_mul, mul_div_cancel_left₀ _ (ne_of_gt ha)]
      have hF_an : AnalyticOnNhd ℝ kleinF Set.univ := kleinF_analytic
      have hK_an : AnalyticOnNhd ℝ (kleinK c) Set.univ := kleinK_analytic hc0 hc1
      have hF_cont := continuous_iff_continuousAt.mpr fun x => (hF_an x (mem_univ _)).continuousAt
      have hF1_cont := continuous_iff_continuousAt.mpr fun x => (hF_an.deriv x (mem_univ _)).continuousAt
      have hK_cont := continuous_iff_continuousAt.mpr fun x => (hK_an x (mem_univ _)).continuousAt
      have hK1_cont := continuous_iff_continuousAt.mpr fun x => (hK_an.deriv x (mem_univ _)).continuousAt
      have hHz_cont_u : Continuous (fun u => kleinHz c n₀ z u) := by
        unfold kleinHz
        exact ((hF1_cont.comp (continuous_const.add (continuous_const.mul continuous_id))).mul
            (hK_cont.comp (continuous_const.add (continuous_const.mul continuous_id)))).add
          ((hF_cont.comp (continuous_const.add (continuous_const.mul continuous_id))).mul
            (hK1_cont.comp (continuous_const.add (continuous_const.mul continuous_id))))
      have hpart1 := integral_weight_comp_full_turn hρ (le_of_lt hM1) hHz_cont_u (fun u => hHz_le z u)
      have hθ_cont : Continuous (kleinTheta (kleinRho n₀ a)) :=
        continuous_const.mul (Real.continuous_arctan.comp (Real.continuous_sin.div_const _))
      have hW_cont : Continuous (fun t => 2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) t) :=
        continuous_const.div (continuous_const.add (Real.continuous_sin.pow 2))
          (fun t => ne_of_gt (kleinD_pos hρ t))
      have hHzsol_cont : Continuous (fun t => kleinHz c n₀ (kleinSol c n₀ a z t) (kleinTheta (kleinRho n₀ a) t)) := by
        unfold kleinHz
        exact ((hF1_cont.comp (hsol.1.add (continuous_const.mul hθ_cont))).mul
            (hK_cont.comp (hsol.1.add (continuous_const.mul hθ_cont)))).add
          ((hF_cont.comp (hsol.1.add (continuous_const.mul hθ_cont))).mul
            (hK1_cont.comp (hsol.1.add (continuous_const.mul hθ_cont))))
      have hpart2 : |(∫ t in (0 : ℝ)..(2 * Real.pi),
            (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) t) *
              (kleinHz c n₀ (kleinSol c n₀ a z t) (kleinTheta (kleinRho n₀ a) t) * v (kleinClamp t))) -
          ∫ t in (0 : ℝ)..(2 * Real.pi),
            (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) t) *
              kleinHz c n₀ z (kleinTheta (kleinRho n₀ a) t)| ≤
          (32 * Real.pi ^ 2 * M₁ ^ 2 + 32 * Real.pi ^ 2 * M₀ * M₂) * a := by
        have hsub := intervalIntegral.integral_sub
          (f := fun t => (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) t) *
            (kleinHz c n₀ (kleinSol c n₀ a z t) (kleinTheta (kleinRho n₀ a) t) * v (kleinClamp t)))
          (g := fun t => (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) t) *
            kleinHz c n₀ z (kleinTheta (kleinRho n₀ a) t))
          (a := 0) (b := 2 * Real.pi)
          ((hW_cont.mul (hHzsol_cont.mul (v.continuous.comp kleinClamp_continuous))).intervalIntegrable
            (μ := MeasureTheory.volume) _ _)
          ((hW_cont.mul (hHz_cont_u.comp hθ_cont)).intervalIntegrable (μ := MeasureTheory.volume) _ _)
        rw [← hsub]
        calc |∫ t in (0 : ℝ)..(2 * Real.pi), _|
            ≤ ∫ t in (0 : ℝ)..(2 * Real.pi),
                |(2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) t) *
                  (kleinHz c n₀ (kleinSol c n₀ a z t) (kleinTheta (kleinRho n₀ a) t) * v (kleinClamp t)) -
                 (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) t) *
                  kleinHz c n₀ z (kleinTheta (kleinRho n₀ a) t)| :=
              intervalIntegral.abs_integral_le_integral_abs (by positivity)
          _ ≤ ∫ t in (0 : ℝ)..(2 * Real.pi),
                ((8 * Real.pi * M₁ ^ 2 + 8 * Real.pi * M₀ * M₂) * a) *
                  (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) t) := by
              refine intervalIntegral.integral_mono_on (by positivity)
                (((hW_cont.mul (hHzsol_cont.mul (v.continuous.comp kleinClamp_continuous))).sub
                  (hW_cont.mul (hHz_cont_u.comp hθ_cont))).abs.intervalIntegrable
                  (μ := MeasureTheory.volume) _ _)
                ((continuous_const.mul hW_cont).intervalIntegrable (μ := MeasureTheory.volume) _ _)
                fun t ht => ?_
              rw [← mul_sub, abs_mul, abs_of_nonneg (div_nonneg (by positivity) (le_of_lt (kleinD_pos hρ t)))]
              have hdecomp : kleinHz c n₀ (kleinSol c n₀ a z t) (kleinTheta (kleinRho n₀ a) t) * v (kleinClamp t) -
                  kleinHz c n₀ z (kleinTheta (kleinRho n₀ a) t) =
                  (kleinHz c n₀ (kleinSol c n₀ a z t) (kleinTheta (kleinRho n₀ a) t) -
                    kleinHz c n₀ z (kleinTheta (kleinRho n₀ a) t)) * v (kleinClamp t) +
                  kleinHz c n₀ z (kleinTheta (kleinRho n₀ a) t) * (v (kleinClamp t) - 1) := by ring
              rw [hdecomp]
              have hv_sub : |v (kleinClamp t) - 1| ≤ 8 * Real.pi * M₁ * a := hv_bound (kleinClamp t)
              have hv_abs : |v (kleinClamp t)| ≤ 2 := by
                have h8 : 8 * Real.pi * M₁ * a < 1 := by linarith [hcontr]
                rw [abs_le]
                exact ⟨by linarith [(abs_le.mp hv_sub).1], by linarith [(abs_le.mp hv_sub).2]⟩
              have hHz_d := le_trans (hHz_lip (kleinSol c n₀ a z t) z (kleinTheta (kleinRho n₀ a) t))
                (mul_le_mul_of_nonneg_left (kleinSol_sub_le hc0 hc1 n₀ ha hM0 hM1 hH_le hH_lip hcontr1 z ht)
                  (le_of_lt hM2))
              have htri := abs_add_le
                ((kleinHz c n₀ (kleinSol c n₀ a z t) (kleinTheta (kleinRho n₀ a) t) -
                  kleinHz c n₀ z (kleinTheta (kleinRho n₀ a) t)) * v (kleinClamp t))
                (kleinHz c n₀ z (kleinTheta (kleinRho n₀ a) t) * (v (kleinClamp t) - 1))
              rw [abs_mul, abs_mul] at htri
              have hb1 := mul_le_mul hHz_d hv_abs (abs_nonneg _) (by positivity)
              have hb2 := mul_le_mul (hHz_le z (kleinTheta (kleinRho n₀ a) t)) hv_sub (abs_nonneg _) (le_of_lt hM1)
              have hinner : |(kleinHz c n₀ (kleinSol c n₀ a z t) (kleinTheta (kleinRho n₀ a) t) -
                    kleinHz c n₀ z (kleinTheta (kleinRho n₀ a) t)) * v (kleinClamp t) +
                  kleinHz c n₀ z (kleinTheta (kleinRho n₀ a) t) * (v (kleinClamp t) - 1)| ≤
                  (8 * Real.pi * M₁ ^ 2 + 8 * Real.pi * M₀ * M₂) * a := by
                have heq : M₂ * (4 * Real.pi * M₀ * a) * 2 + M₁ * (8 * Real.pi * M₁ * a) =
                    (8 * Real.pi * M₁ ^ 2 + 8 * Real.pi * M₀ * M₂) * a := by ring
                linarith
              have hmul := mul_le_mul_of_nonneg_left hinner
                (div_nonneg (show 0 ≤ 2 * kleinRho n₀ a by positivity) (le_of_lt (kleinD_pos hρ t)))
              calc 2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) t *
                    |(kleinHz c n₀ (kleinSol c n₀ a z t) (kleinTheta (kleinRho n₀ a) t) -
                        kleinHz c n₀ z (kleinTheta (kleinRho n₀ a) t)) * v (kleinClamp t) +
                      kleinHz c n₀ z (kleinTheta (kleinRho n₀ a) t) * (v (kleinClamp t) - 1)|
                  ≤ 2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) t *
                    ((8 * Real.pi * M₁ ^ 2 + 8 * Real.pi * M₀ * M₂) * a) := hmul
                _ = ((8 * Real.pi * M₁ ^ 2 + 8 * Real.pi * M₀ * M₂) * a) *
                    (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) t) := by ring
          _ = ((8 * Real.pi * M₁ ^ 2 + 8 * Real.pi * M₀ * M₂) * a) *
                ∫ t in (0 : ℝ)..(2 * Real.pi), (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) t) :=
              intervalIntegral.integral_const_mul _ _
          _ ≤ ((8 * Real.pi * M₁ ^ 2 + 8 * Real.pi * M₀ * M₂) * a) * (4 * Real.pi) :=
              mul_le_mul_of_nonneg_left (integral_weight_full_turn hρ) (by positivity)
          _ = (32 * Real.pi ^ 2 * M₁ ^ 2 + 32 * Real.pi ^ 2 * M₀ * M₂) * a := by ring
      rw [hP'_int]
      have htri := abs_add_le
        ((∫ t in (0 : ℝ)..(2 * Real.pi), (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) t) *
            (kleinHz c n₀ (kleinSol c n₀ a z t) (kleinTheta (kleinRho n₀ a) t) * v (kleinClamp t))) -
         ∫ t in (0 : ℝ)..(2 * Real.pi), (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) t) *
            kleinHz c n₀ z (kleinTheta (kleinRho n₀ a) t))
        ((∫ t in (0 : ℝ)..(2 * Real.pi), (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) t) *
            kleinHz c n₀ z (kleinTheta (kleinRho n₀ a) t)) -
         2 * ∫ u in (-Real.pi)..Real.pi, kleinHz c n₀ z u)
      have hsimp : ∀ x y w : ℝ, (x - y) + (y - w) = x - w := fun _ _ _ => by ring
      rw [hsimp] at htri
      have hρM1 : (8 + 4 * Real.pi) * kleinRho n₀ a * M₁ ≤ (8 + 4 * Real.pi) * M₁ * a := by
        have hpos : 0 ≤ (8 + 4 * Real.pi) * M₁ := by positivity
        calc (8 + 4 * Real.pi) * kleinRho n₀ a * M₁
            = (8 + 4 * Real.pi) * M₁ * kleinRho n₀ a := by ring
          _ ≤ (8 + 4 * Real.pi) * M₁ * a := mul_le_mul_of_nonneg_left hρ_le hpos
      dsimp only [C1]; linarith
    -- Divide both estimates by `Kres` (and use `1 / (n₀ + 1) ≤ 1`):
    have hterm0 : |g z - (Real.sin (((n₀ + 1 : ℕ) : ℝ) * z) + kleinErr c n₀ z)| ≤ C0 * a / Kres := by
      have hrew : g z - (Real.sin (((n₀ + 1 : ℕ) : ℝ) * z) + kleinErr c n₀ z) =
          -((kleinP c n₀ a z - z) / a - 2 * ∫ u in (-Real.pi)..Real.pi, kleinH c n₀ z u) / Kres := by
        dsimp only [g]; rw [hres0]; field_simp [ne_of_gt ha, ne_of_gt hKres_pos]; ring
      rw [hrew, abs_div, abs_neg, abs_of_pos hKres_pos]
      exact div_le_div_of_nonneg_right hC0_est (le_of_lt hKres_pos)
    have hterm1 : |deriv g z - (((n₀ + 1 : ℕ) : ℝ) * Real.cos (((n₀ + 1 : ℕ) : ℝ) * z) +
        deriv (kleinErr c n₀) z)| / ((n₀ + 1 : ℕ) : ℝ) ≤ C1 * a / Kres := by
      have hrew : deriv g z - (((n₀ + 1 : ℕ) : ℝ) * Real.cos (((n₀ + 1 : ℕ) : ℝ) * z) +
          deriv (kleinErr c n₀) z) =
          -((deriv (kleinP c n₀ a) z - 1) / a - 2 * ∫ u in (-Real.pi)..Real.pi, kleinHz c n₀ z u) / Kres := by
        rw [hg_deriv z, hres1]; field_simp [ne_of_gt ha, ne_of_gt hKres_pos]; ring
      rw [hrew, abs_div, abs_neg, abs_of_pos hKres_pos]
      have hn1 : (1 : ℝ) ≤ ((n₀ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n₀
      calc |(deriv (kleinP c n₀ a) z - 1) / a - 2 * ∫ u in (-Real.pi)..Real.pi, kleinHz c n₀ z u| / Kres /
              ((n₀ + 1 : ℕ) : ℝ)
          ≤ |(deriv (kleinP c n₀ a) z - 1) / a - 2 * ∫ u in (-Real.pi)..Real.pi, kleinHz c n₀ z u| / Kres / 1 :=
            div_le_div_of_nonneg_left (by positivity) zero_lt_one hn1
        _ = |(deriv (kleinP c n₀ a) z - 1) / a - 2 * ∫ u in (-Real.pi)..Real.pi, kleinHz c n₀ z u| / Kres :=
            div_one _
        _ ≤ C1 * a / Kres := div_le_div_of_nonneg_right hC1_est (le_of_lt hKres_pos)
    have hsum_eq : C0 * a / Kres + C1 * a / Kres = (C0 + C1) * a / Kres := by ring
    linarith
  obtain ⟨hcard_g, hsimple_g⟩ := exact_two_n_simple_zeros hc0 hc1 n₀ hg_diff hg_per hg_close
  have hzero_iff : ∀ z, g z = 0 ↔ kleinP c n₀ a z = z := fun z => by
    dsimp only [g]
    have hden : a * Kres ≠ 0 := ne_of_gt (mul_pos ha hKres_pos)
    rw [div_eq_zero_iff, neg_eq_zero, sub_eq_zero]
    exact ⟨fun h => h.resolve_right hden, Or.inl⟩
  have hcard_P : {z ∈ Ico (0 : ℝ) (2 * Real.pi) | kleinP c n₀ a z = z}.encard = (2 * (n₀ + 1) : ℕ∞) := by
    convert hcard_g using 2
    ext z; simp [hzero_iff z]
  have hhyp : ∀ z, kleinP c n₀ a z = z → 0 < deriv (kleinP c n₀ a) z ∧ deriv (kleinP c n₀ a) z ≠ 1 := by
    intro z hz
    refine ⟨(hP_pos_deriv z).1, fun h1 => ?_⟩
    have hdg := hsimple_g z ((hzero_iff z).mpr hz)
    rw [hg_deriv z, h1, sub_self, neg_zero, zero_div] at hdg
    exact hdg rfl
  exact ⟨hP_diff, hP_mono, hP_per, hP_dev, hR_anti, hR_per, hRR, hcard_P, hhyp⟩

end SurfaceCycles
