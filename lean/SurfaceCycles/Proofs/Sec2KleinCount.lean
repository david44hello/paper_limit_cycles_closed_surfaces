-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SurfaceCycles.Defs
public import SurfaceCycles.Proofs.Sec2RP2AndDiffeo
public import SurfaceCycles.Proofs.Sec2KleinODE
public import SurfaceCycles.Proofs.Sec2KleinAnalyticReturn
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Section 2.1: Exact periodic orbit count and separation on the Klein bottle and torus

This module completes the unconditional realization theorem on the Klein bottle `K`
(`theorem_sec2_klein_bottle_exact_count_proof`) and exports the unbounded-hyperbolic-orbit
two-parameter real analytic family on `T²` (`torus_unbounded_hyperbolic_family`) used in
`Sec2Surfaces.lean` to construct counterexamples on `Σ_g` (`g ≥ 2`) and `N_h` (`h ≥ 3`):

1. Pure 1D circle combinatorics from `kleinP_exact_hyperbolic_fixed_points`:
   - No higher periodic points of `P`.
   - Exact `2` fixed points of `R` mod `2π` (one-sided hyperbolic orbits on `K`).
   - Exact `n - 1` disjoint 2-cycles of `R` mod `2π` (two-sided hyperbolic orbits on `K`).
2. Local transition structure on `IsStandardTorus2 T2` and `IsStandardKleinBottle T2 K`,
   giving the compact jointly real analytic two-parameter families `kleinTorusFamily`
   on `T2` and `kleinBottleFamily` on `K` (with `(ε, a) = (sin α, sin β)` and `c = 1/2`).
3. Global time-parametrized integral curves from `kleinSol`, covering every integral curve
   via `integralCurve_unique`.
4. Exact periodic orbit counts (`2n` on `T2`, `n + 1` on `K`), hyperbolicity of every
   periodic orbit (using `klein_return_maps_analytic`), and exact separation count
   (`2` non-separating, `n - 1` separating on `K`).
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff Classical

namespace SurfaceCycles

/-! ## 1. Pure 1D circle combinatorics for `P` and `R` -/

/-- Reduce a real number modulo `2π` into `[0, 2π)`. -/
noncomputable def modTwoPi (z : ℝ) : ℝ :=
  z - (⌊z / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi)

lemma modTwoPi_mem (z : ℝ) : modTwoPi z ∈ Ico (0 : ℝ) (2 * Real.pi) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  unfold modTwoPi
  constructor
  · have hle : (⌊z / (2 * Real.pi)⌋ : ℝ) ≤ z / (2 * Real.pi) := Int.floor_le _
    have := (le_div_iff₀ h2pi).mp hle
    linarith
  · have hlt : z / (2 * Real.pi) < (⌊z / (2 * Real.pi)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have := (div_lt_iff₀ h2pi).mp hlt
    linarith

lemma modTwoPi_eq_self {z : ℝ} (hz : z ∈ Ico (0 : ℝ) (2 * Real.pi)) : modTwoPi z = z := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  unfold modTwoPi
  have hfl : ⌊z / (2 * Real.pi)⌋ = 0 := by
    rw [Int.floor_eq_iff]
    constructor
    · simp only [Int.cast_zero]; exact div_nonneg hz.1 (le_of_lt h2pi)
    · simp only [Int.cast_zero, zero_add]; exact (div_lt_one h2pi).mpr hz.2
  rw [hfl]; simp

lemma modTwoPi_eq_iff (x y : ℝ) :
    modTwoPi x = modTwoPi y ↔ ∃ k : ℤ, x = y + (k : ℝ) * (2 * Real.pi) := by
  constructor
  · intro h
    refine ⟨⌊x / (2 * Real.pi)⌋ - ⌊y / (2 * Real.pi)⌋, ?_⟩
    unfold modTwoPi at h
    push_cast
    linarith
  · rintro ⟨k, rfl⟩
    unfold modTwoPi
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hdiv : (y + (k : ℝ) * (2 * Real.pi)) / (2 * Real.pi) = y / (2 * Real.pi) + (k : ℝ) := by
      field_simp [h2pi]
    rw [hdiv, Int.floor_add_intCast]
    push_cast; ring

lemma modTwoPi_add_int (z : ℝ) (k : ℤ) :
    modTwoPi (z + (k : ℝ) * (2 * Real.pi)) = modTwoPi z :=
  (modTwoPi_eq_iff _ _).mpr ⟨k, rfl⟩

lemma modTwoPi_eq_iff_addCircle (x y : ℝ) :
    ((x : AddCircle (2 * Real.pi)) = (y : AddCircle (2 * Real.pi))) ↔
      ∃ k : ℤ, x = y + (k : ℝ) * (2 * Real.pi) := by
  rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    simp only [zsmul_eq_mul] at hk
    linarith
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    simp only [zsmul_eq_mul]
    ring

lemma int_eq_of_abs_sub_lt_one {a b : ℤ} (h : |((a - b : ℤ) : ℝ)| < 1) : a = b := by
  rw [abs_lt] at h
  have h1 : a - b < 1 := by exact_mod_cast h.2
  have h2 : -1 < a - b := by exact_mod_cast h.1
  omega

lemma int_odd_abs_not_lt_one (k : ℤ) (h : |((2 * k + 1 : ℤ) : ℝ)| < 1) : False := by
  rw [abs_lt] at h
  have h1 : 2 * k + 1 < 1 := by exact_mod_cast h.2
  have h2 : -1 < 2 * k + 1 := by exact_mod_cast h.1
  omega

lemma int_odd_sub_abs_not_lt_one (k : ℤ) (h : |((2 * k - 1 : ℤ) : ℝ)| < 1) : False := by
  rw [abs_lt] at h
  have h1 : 2 * k - 1 < 1 := by exact_mod_cast h.2
  have h2 : -1 < 2 * k - 1 := by exact_mod_cast h.1
  omega

lemma analyticAt_fin2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₀ f₁ : E → ℝ} {x : E} (h₀ : AnalyticAt ℝ f₀ x) (h₁ : AnalyticAt ℝ f₁ x) :
    AnalyticAt ℝ (fun p => ![f₀ p, f₁ p]) x := by
  have heq : (fun p => ![f₀ p, f₁ p]) = fun p => f₀ p • (![1, 0] : Fin 2 → ℝ) + f₁ p • (![0, 1] : Fin 2 → ℝ) := by
    funext p; ext i; fin_cases i <;> simp
  rw [heq]
  exact (h₀.smul analyticAt_const).add (h₁.smul analyticAt_const)

lemma hasDerivAt_fin2 {f₀ f₁ : ℝ → ℝ} {d₀ d₁ x : ℝ}
    (h₀ : HasDerivAt f₀ d₀ x) (h₁ : HasDerivAt f₁ d₁ x) :
    HasDerivAt (fun t => ![f₀ t, f₁ t]) ![d₀, d₁] x := by
  have heq : (fun t => ![f₀ t, f₁ t]) = fun t => f₀ t • (![1, 0] : Fin 2 → ℝ) + f₁ t • (![0, 1] : Fin 2 → ℝ) := by
    funext t; ext i; fin_cases i <;> simp
  have hvec : ![d₀, d₁] = d₀ • (![1, 0] : Fin 2 → ℝ) + d₁ • (![0, 1] : Fin 2 → ℝ) := by
    ext i; fin_cases i <;> simp
  rw [heq, hvec]
  exact (h₀.smul_const (![1, 0] : Fin 2 → ℝ)).add (h₁.smul_const (![0, 1] : Fin 2 → ℝ))

lemma kleinTdot_continuous (c ε a : ℝ) : Continuous (fun p : ℝ × ℝ => kleinTdot c ε a p.1 p.2) := by
  unfold kleinTdot kleinD kleinMVal
  have hD : Continuous (fun p : ℝ × ℝ => (ε * a) ^ 2 + Real.sin p.1 ^ 2) :=
    continuous_const.add ((Real.continuous_sin.comp continuous_fst).pow 2)
  have hM : Continuous (fun p : ℝ × ℝ =>
      (1 + c ^ 2) * ((ε * a) ^ 2 + Real.sin p.1 ^ 2) -
        2 * c * (((ε * a) ^ 2 - Real.sin p.1 ^ 2) * Real.cos p.2 +
          2 * (ε * a) * Real.sin p.1 * Real.sin p.2)) :=
    (continuous_const.mul hD).sub
      (continuous_const.mul
        (((continuous_const.sub ((Real.continuous_sin.comp continuous_fst).pow 2)).mul
            (Real.continuous_cos.comp continuous_snd)).add
          (((continuous_const.mul (Real.continuous_sin.comp continuous_fst)).mul
            (Real.continuous_sin.comp continuous_snd)))))
  exact hD.mul hM

lemma add_int_mul_two_pi_eq_of_mem_Ico {x y : ℝ}
    (hx : x ∈ Ico (0 : ℝ) (2 * Real.pi)) (hy : y ∈ Ico (0 : ℝ) (2 * Real.pi))
    {k : ℤ} (h : x = y + (k : ℝ) * (2 * Real.pi)) : x = y ∧ k = 0 := by
  have hm : modTwoPi x = modTwoPi y := (modTwoPi_eq_iff x y).mpr ⟨k, h⟩
  rw [modTwoPi_eq_self hx, modTwoPi_eq_self hy] at hm
  refine ⟨hm, ?_⟩
  rw [hm] at h
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hk0 : (k : ℝ) * (2 * Real.pi) = 0 := by linarith
  exact Int.cast_eq_zero.mp ((mul_eq_zero.mp hk0).resolve_right h2pi)

lemma circle_lift_add_int {f : ℝ → ℝ} (hf : ∀ z, f (z + 2 * Real.pi) = f z + 2 * Real.pi)
    (k : ℤ) (z : ℝ) : f (z + (k : ℝ) * (2 * Real.pi)) = f z + (k : ℝ) * (2 * Real.pi) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h1 : z + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) = (z + ((n : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
      push_cast; ring
    rw [h1, hf, ih]; push_cast; ring
  | pred n ih =>
    have h1 := hf (z + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi))
    have h2 : z + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
        z + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    rw [h2, ih] at h1
    push_cast at h1 ⊢; linarith

lemma circle_antilift_add_int {f : ℝ → ℝ} (hf : ∀ z, f (z + 2 * Real.pi) = f z - 2 * Real.pi)
    (k : ℤ) (z : ℝ) : f (z + (k : ℝ) * (2 * Real.pi)) = f z - (k : ℝ) * (2 * Real.pi) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h1 : z + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) = (z + ((n : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
      push_cast; ring
    rw [h1, hf, ih]; push_cast; ring
  | pred n ih =>
    have h1 := hf (z + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi))
    have h2 : z + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
        z + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    rw [h2, ih] at h1
    push_cast at h1 ⊢; linarith

lemma circle_lift_iterate_add_int {f : ℝ → ℝ} (hf : ∀ z, f (z + 2 * Real.pi) = f z + 2 * Real.pi)
    (m : ℕ) (k : ℤ) (z : ℝ) :
    f^[m] (z + (k : ℝ) * (2 * Real.pi)) = f^[m] z + (k : ℝ) * (2 * Real.pi) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, circle_lift_add_int hf]

/-- A strictly increasing circle lift with at least one fixed point has no higher periodic points
mod `2π`: any `P^[m] z = z + 2π j` (`m ≥ 1`) implies `j = 0` and `P z = z`. -/
lemma circle_lift_no_higher_period {P : ℝ → ℝ}
    (hmono : StrictMono P) (hper : ∀ z, P (z + 2 * Real.pi) = P z + 2 * Real.pi)
    {z₀ : ℝ} (hz₀ : P z₀ = z₀) {m : ℕ} (hm : 0 < m) {z : ℝ} {j : ℤ}
    (hper_z : P^[m] z = z + (j : ℝ) * (2 * Real.pi)) : j = 0 ∧ P z = z := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  -- Sandwich `z` between two integer shifts of the fixed point `z₀`:
  set k : ℤ := ⌊(z - z₀) / (2 * Real.pi)⌋
  have hlo : z₀ + (k : ℝ) * (2 * Real.pi) ≤ z := by
    have := (le_div_iff₀ h2pi).mp (Int.floor_le ((z - z₀) / (2 * Real.pi)))
    linarith
  have hhi : z < z₀ + ((k + 1 : ℤ) : ℝ) * (2 * Real.pi) := by
    have := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one ((z - z₀) / (2 * Real.pi)))
    push_cast; linarith
  have hfix_lo : P (z₀ + (k : ℝ) * (2 * Real.pi)) = z₀ + (k : ℝ) * (2 * Real.pi) := by
    rw [circle_lift_add_int hper, hz₀]
  have hfix_hi : P (z₀ + ((k + 1 : ℤ) : ℝ) * (2 * Real.pi)) =
      z₀ + ((k + 1 : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [circle_lift_add_int hper, hz₀]
  have hiter_mono : StrictMono (P^[m]) := hmono.iterate m
  have hiter_lo : P^[m] (z₀ + (k : ℝ) * (2 * Real.pi)) = z₀ + (k : ℝ) * (2 * Real.pi) :=
    Function.IsFixedPt.iterate (f := P) hfix_lo m
  have hiter_hi : P^[m] (z₀ + ((k + 1 : ℤ) : ℝ) * (2 * Real.pi)) =
      z₀ + ((k + 1 : ℤ) : ℝ) * (2 * Real.pi) :=
    Function.IsFixedPt.iterate (f := P) hfix_hi m
  have hPm_lo : z₀ + (k : ℝ) * (2 * Real.pi) ≤ P^[m] z := by
    rw [← hiter_lo]; exact hiter_mono.monotone hlo
  have hPm_hi : P^[m] z < z₀ + ((k + 1 : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [← hiter_hi]; exact hiter_mono hhi
  rw [hper_z] at hPm_lo hPm_hi
  have hj0 : j = 0 := by
    have hlt1 : (j : ℝ) < 1 := by
      have : (j : ℝ) * (2 * Real.pi) < 2 * Real.pi := by push_cast at hPm_hi; linarith
      nlinarith
    have hgt1 : (-1 : ℝ) < (j : ℝ) := by
      have : -(2 * Real.pi) < (j : ℝ) * (2 * Real.pi) := by push_cast at hhi; linarith
      nlinarith
    have h1 : j < 1 := by exact_mod_cast hlt1
    have h2 : -1 < j := by exact_mod_cast hgt1
    omega
  refine ⟨hj0, ?_⟩
  rw [hj0] at hper_z
  simp only [Int.cast_zero, zero_mul, add_zero] at hper_z
  rcases lt_trichotomy (P z) z with hlt | heq | hgt
  · have hdec : ∀ r : ℕ, 0 < r → P^[r] z < z := by
      intro r hr
      induction r with
      | zero => omega
      | succ r ih =>
        cases r with
        | zero => simpa using hlt
        | succ r =>
          rw [Function.iterate_succ_apply']
          exact lt_trans (hmono (ih (Nat.succ_pos r))) hlt
    exact absurd hper_z (ne_of_lt (hdec m hm))
  · exact heq
  · have hinc : ∀ r : ℕ, 0 < r → z < P^[r] z := by
      intro r hr
      induction r with
      | zero => omega
      | succ r ih =>
        cases r with
        | zero => simpa using hgt
        | succ r =>
          rw [Function.iterate_succ_apply']
          exact lt_trans hgt (hmono (ih (Nat.succ_pos r)))
    exact absurd hper_z (ne_of_gt (hinc m hm))

/-- A continuous strictly decreasing map `R : ℝ → ℝ` with `R (z + 2π) = R z - 2π` has
exact 2 points in `[0, 2π)` satisfying `R z ≡ z (mod 2π)`. -/
lemma circle_antilift_exact_two_fixed {R : ℝ → ℝ}
    (hcont : Continuous R) (hanti : StrictAnti R)
    (hper : ∀ z, R (z + 2 * Real.pi) = R z - 2 * Real.pi) :
    ∃ z_a z_b : ℝ, ∃ k₀ : ℤ,
      0 ≤ z_a ∧ z_a < z_b ∧ z_b < 2 * Real.pi ∧
      R z_a = z_a + (k₀ : ℝ) * (2 * Real.pi) ∧
      R z_b = z_b + ((k₀ - 1 : ℤ) : ℝ) * (2 * Real.pi) ∧
      ∀ z ∈ Ico (0 : ℝ) (2 * Real.pi),
        (∃ k : ℤ, R z = z + (k : ℝ) * (2 * Real.pi)) ↔ z = z_a ∨ z = z_b := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  let h : ℝ → ℝ := fun z => R z - z
  have hh_cont : Continuous h := hcont.sub continuous_id
  have hh_anti : StrictAnti h := fun x y hxy => by
    dsimp only [h]; linarith [hanti hxy]
  have hh_shift : h (2 * Real.pi) = h 0 - 4 * Real.pi := by
    dsimp only [h]; have := hper 0; rw [zero_add] at this; linarith
  set k₀ : ℤ := ⌊h 0 / (2 * Real.pi)⌋
  have hk0_le : (k₀ : ℝ) * (2 * Real.pi) ≤ h 0 := by
    have := Int.floor_le (h 0 / (2 * Real.pi))
    exact (le_div_iff₀ h2pi).mp this
  have hk0_lt : h 0 < ((k₀ : ℝ) + 1) * (2 * Real.pi) := by
    have := Int.lt_floor_add_one (h 0 / (2 * Real.pi))
    exact (div_lt_iff₀ h2pi).mp this
  have hk0_gt : h (2 * Real.pi) < (k₀ : ℝ) * (2 * Real.pi) := by linarith
  have hk1_gt : h (2 * Real.pi) < ((k₀ - 1 : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; linarith
  have hk1_lt : ((k₀ - 1 : ℤ) : ℝ) * (2 * Real.pi) < (k₀ : ℝ) * (2 * Real.pi) := by push_cast; linarith
  -- Existence of `z_a, z_b ∈ [0, 2π)` by IVT:
  have hIVT := intermediate_value_Icc' (le_of_lt h2pi) hh_cont.continuousOn
  obtain ⟨z_a, hz_a_mem, hz_a_eq⟩ := hIVT ⟨le_of_lt hk0_gt, hk0_le⟩
  obtain ⟨z_b, hz_b_mem, hz_b_eq⟩ := hIVT ⟨le_of_lt hk1_gt, le_trans (le_of_lt hk1_lt) hk0_le⟩
  have hza_lt_zb : z_a < z_b := by
    rcases lt_trichotomy z_a z_b with hlt | heq | hgt
    · exact hlt
    · rw [heq] at hz_a_eq; linarith [hz_a_eq, hz_b_eq, hk1_lt]
    · have := hh_anti hgt; linarith
  have hzb_lt : z_b < 2 * Real.pi := by
    rcases lt_or_eq_of_le hz_b_mem.2 with hlt | heq
    · exact hlt
    · rw [heq] at hz_b_eq; linarith
  refine ⟨z_a, z_b, k₀, hz_a_mem.1, hza_lt_zb, hzb_lt, ?_, ?_, ?_⟩
  · dsimp only [h] at hz_a_eq; linarith
  · dsimp only [h] at hz_b_eq; linarith
  · intro z hz
    constructor
    · rintro ⟨k, hk⟩
      have hhz : h z = (k : ℝ) * (2 * Real.pi) := by dsimp only [h]; linarith
      have hle0 : h z ≤ h 0 := hh_anti.antitone hz.1
      have hgt2pi : h (2 * Real.pi) < h z := hh_anti hz.2
      rw [hhz] at hle0 hgt2pi
      have hk_le : k ≤ k₀ := by
        have : (k : ℝ) < (k₀ : ℝ) + 1 := by nlinarith
        have : k < k₀ + 1 := by exact_mod_cast this
        omega
      have hk_ge : k₀ - 1 ≤ k := by
        have : (k₀ : ℝ) - 2 < (k : ℝ) := by nlinarith
        have : k₀ - 2 < k := by exact_mod_cast this
        omega
      have hcases : k = k₀ ∨ k = k₀ - 1 := by omega
      rcases hcases with rfl | rfl
      · left; exact hh_anti.injective (hhz.trans hz_a_eq.symm)
      · right; exact hh_anti.injective (hhz.trans hz_b_eq.symm)
    · rintro (rfl | rfl)
      · exact ⟨k₀, by dsimp only [h] at hz_a_eq; linarith⟩
      · exact ⟨k₀ - 1, by dsimp only [h] at hz_b_eq; linarith⟩

/-- Given a finite set `S` of cardinality `2n` with an involution `τ : S → S` having exact
`2` fixed points `a ≠ b`, the set of `τ`-orbits `{{x, τ x} | x ∈ S}` has cardinality `n + 1`,
and the set of 2-element orbits `{{x, τ x} | x ∈ S, τ x ≠ x}` has cardinality `n - 1`. -/
lemma involution_orbit_counts {α : Type*} [DecidableEq α] (S : Finset α) (τ : α → α)
    (n : ℕ) (hn : 1 ≤ n) (hcard : S.card = 2 * n)
    (hmaps : ∀ x ∈ S, τ x ∈ S) (hinv : ∀ x ∈ S, τ (τ x) = x)
    (a b : α) (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (hfix : ∀ x ∈ S, τ x = x ↔ x = a ∨ x = b) :
    (S.image (fun x => ({x, τ x} : Finset α))).card = n + 1 ∧
    ((S.filter (fun x => τ x ≠ x)).image (fun x => ({x, τ x} : Finset α))).card = n - 1 := by
  let S2 : Finset α := S.filter (fun x => τ x ≠ x)
  let O2 : Finset (Finset α) := S2.image (fun x => ({x, τ x} : Finset α))
  let Oall : Finset (Finset α) := S.image (fun x => ({x, τ x} : Finset α))
  -- First compute `S2.card = 2 * n - 2`:
  have hS2_eq : S2 = (S.erase a).erase b := by
    ext x
    simp only [S2, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hx, hne⟩
      refine ⟨?_, ?_, hx⟩
      · intro hxb; subst hxb; exact hne ((hfix x hx).mpr (Or.inr rfl))
      · intro hxa; subst hxa; exact hne ((hfix x hx).mpr (Or.inl rfl))
    · rintro ⟨hxb, hxa, hx⟩
      exact ⟨hx, fun h => by rcases (hfix x hx).mp h with rfl | rfl <;> contradiction⟩
  have hS2_card : S2.card = 2 * (n - 1) := by
    rw [hS2_eq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩),
      Finset.card_erase_of_mem ha, hcard]
    omega
  -- Fiber of `x ↦ {x, τ x}` over every `C ∈ O2` has cardinality 2:
  have hfib2 : ∀ C ∈ O2, (S2.filter (fun x => ({x, τ x} : Finset α) = C)).card = 2 := by
    intro C hC
    obtain ⟨x, hxS2, rfl⟩ := Finset.mem_image.mp hC
    have hxS : x ∈ S := (Finset.mem_filter.mp hxS2).1
    have hxne : τ x ≠ x := (Finset.mem_filter.mp hxS2).2
    have hτxS2 : τ x ∈ S2 := by
      refine Finset.mem_filter.mpr ⟨hmaps x hxS, ?_⟩
      rw [hinv x hxS]; exact hxne.symm
    have heq : S2.filter (fun y => ({y, τ y} : Finset α) = {x, τ x}) = {x, τ x} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hpair⟩
        have hy : y ∈ ({x, τ x} : Finset α) := hpair ▸ Finset.mem_insert_self y {τ y}
        simpa using hy
      · rintro (rfl | rfl)
        · exact ⟨hxS2, rfl⟩
        · refine ⟨hτxS2, ?_⟩
          rw [hinv x hxS, Finset.pair_comm]
    rw [heq, Finset.card_pair hxne.symm]
  have hS2_sum : S2.card = ∑ C ∈ O2, (S2.filter (fun x => ({x, τ x} : Finset α) = C)).card := by
    simpa [O2] using Finset.card_eq_sum_card_image (fun x => ({x, τ x} : Finset α)) S2
  have hO2_card : O2.card = n - 1 := by
    rw [Finset.sum_congr rfl hfib2, Finset.sum_const, smul_eq_mul] at hS2_sum
    omega
  -- Now `Oall = insert {a} (insert {b} O2)` with `{a}`, `{b}` disjoint from `O2` and distinct:
  have hOall_eq : Oall = insert ({a} : Finset α) (insert ({b} : Finset α) O2) := by
    ext C
    simp only [Oall, O2, S2, Finset.mem_insert, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨x, hxS, rfl⟩
      by_cases hfx : τ x = x
      · rcases (hfix x hxS).mp hfx with rfl | rfl
        · left; rw [hfx]; simp
        · right; left; rw [hfx]; simp
      · right; right; exact ⟨x, ⟨hxS, hfx⟩, rfl⟩
    · rintro (rfl | rfl | ⟨x, ⟨hxS, _⟩, rfl⟩)
      · exact ⟨a, ha, by rw [(hfix a ha).mpr (Or.inl rfl)]; simp⟩
      · exact ⟨b, hb, by rw [(hfix b hb).mpr (Or.inr rfl)]; simp⟩
      · exact ⟨x, hxS, rfl⟩
  have hne_ab : ({a} : Finset α) ≠ {b} := fun h => hab (Finset.singleton_injective h)
  have ha_not : ({a} : Finset α) ∉ O2 := by
    intro h
    obtain ⟨x, hxS2, hxpair⟩ := Finset.mem_image.mp h
    have hxne : τ x ≠ x := (Finset.mem_filter.mp hxS2).2
    have hcard2 : ({x, τ x} : Finset α).card = 2 := Finset.card_pair hxne.symm
    rw [hxpair, Finset.card_singleton] at hcard2
    omega
  have hb_not : ({b} : Finset α) ∉ O2 := by
    intro h
    obtain ⟨x, hxS2, hxpair⟩ := Finset.mem_image.mp h
    have hxne : τ x ≠ x := (Finset.mem_filter.mp hxS2).2
    have hcard2 : ({x, τ x} : Finset α).card = 2 := Finset.card_pair hxne.symm
    rw [hxpair, Finset.card_singleton] at hcard2
    omega
  have hOall_card : Oall.card = n + 1 := by
    rw [hOall_eq, Finset.card_insert_of_notMem (by simp [hne_ab, ha_not]),
      Finset.card_insert_of_notMem hb_not, hO2_card]
    omega
  exact ⟨hOall_card, hO2_card⟩

/-! ## 2. Local transition structure on `IsStandardTorus2` and `IsStandardKleinBottle` -/

/-- On a standard torus `T2`, every chart transition `T2.trans i j` is locally a translation
`u ↦ u + !(2π k₁, 2π k₂)`, so its Fréchet derivative is the identity everywhere on `transDom`. -/
lemma standardTorus2_trans_local {T2 : RealAnalyticSurface}
    {eT : T2.carrier ≃ₜ Torus2Carrier}
    (heT : ∀ i, ∀ u ∈ T2.target i,
      eT (T2.invFun i u) = ((u 0 : AddCircle (2 * Real.pi)), (u 1 : AddCircle (2 * Real.pi))))
    (i j : T2.idx) {u₀ : Fin 2 → ℝ} (hu₀ : u₀ ∈ T2.transDom i j) :
    ∃ k₁ k₂ : ℤ,
      ∀ᶠ u in 𝓝 u₀,
        T2.trans i j u = ![u 0 + (k₁ : ℝ) * (2 * Real.pi), u 1 + (k₂ : ℝ) * (2 * Real.pi)] := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hopen : IsOpen (T2.transDom i j) :=
    (T2.invFun_cont i).isOpen_inter_preimage (T2.target_open i) (T2.dom_open j)
  have hcont : ContinuousAt (T2.trans i j) u₀ := (T2.trans_analytic i j u₀ hu₀).continuousAt
  have hmod : ∀ u ∈ T2.transDom i j,
      ∃ k₁ k₂ : ℤ, T2.trans i j u 0 - u 0 = (k₁ : ℝ) * (2 * Real.pi) ∧
        T2.trans i j u 1 - u 1 = (k₂ : ℝ) * (2 * Real.pi) := by
    intro u hu
    have hvt : T2.trans i j u ∈ T2.target j := T2.mapsTo_toFun j hu.2
    have heq : eT (T2.invFun j (T2.trans i j u)) = eT (T2.invFun i u) := by
      unfold RealAnalyticManifold.trans; rw [T2.left_inv j hu.2]
    rw [heT j _ hvt, heT i _ hu.1] at heq
    have h0 := (modTwoPi_eq_iff_addCircle _ _).mp (congrArg Prod.fst heq)
    have h1 := (modTwoPi_eq_iff_addCircle _ _).mp (congrArg Prod.snd heq)
    obtain ⟨k₁, hk₁⟩ := h0
    obtain ⟨k₂, hk₂⟩ := h1
    exact ⟨k₁, k₂, by linarith, by linarith⟩
  obtain ⟨k₁, k₂, hk₁, hk₂⟩ := hmod u₀ hu₀
  refine ⟨k₁, k₂, ?_⟩
  have hcont0 : ContinuousAt (fun u : Fin 2 → ℝ => T2.trans i j u 0 - u 0) u₀ :=
    ((continuous_apply 0).continuousAt.comp hcont).sub ((continuous_apply 0).continuousAt)
  have hcont1 : ContinuousAt (fun u : Fin 2 → ℝ => T2.trans i j u 1 - u 1) u₀ :=
    ((continuous_apply 1).continuousAt.comp hcont).sub ((continuous_apply 1).continuousAt)
  have hev0 : ∀ᶠ u in 𝓝 u₀, |(T2.trans i j u 0 - u 0) - (k₁ : ℝ) * (2 * Real.pi)| < Real.pi := by
    have := Metric.tendsto_nhds.mp hcont0.tendsto Real.pi Real.pi_pos
    filter_upwards [this] with u hu
    rw [Real.dist_eq, hk₁] at hu; exact hu
  have hev1 : ∀ᶠ u in 𝓝 u₀, |(T2.trans i j u 1 - u 1) - (k₂ : ℝ) * (2 * Real.pi)| < Real.pi := by
    have := Metric.tendsto_nhds.mp hcont1.tendsto Real.pi Real.pi_pos
    filter_upwards [this] with u hu
    rw [Real.dist_eq, hk₂] at hu; exact hu
  filter_upwards [hopen.mem_nhds hu₀, hev0, hev1] with u hu h0 h1
  obtain ⟨m₁, m₂, hm₁, hm₂⟩ := hmod u hu
  rw [hm₁] at h0; rw [hm₂] at h1
  have hm1_eq : m₁ = k₁ := by
    have hdiff : |((m₁ - k₁ : ℤ) : ℝ)| * (2 * Real.pi) < Real.pi := by
      have : (m₁ : ℝ) * (2 * Real.pi) - (k₁ : ℝ) * (2 * Real.pi) =
          ((m₁ - k₁ : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [this, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h0
      exact h0
    exact int_eq_of_abs_sub_lt_one (by nlinarith [Real.pi_pos])
  have hm2_eq : m₂ = k₂ := by
    have hdiff : |((m₂ - k₂ : ℤ) : ℝ)| * (2 * Real.pi) < Real.pi := by
      have : (m₂ : ℝ) * (2 * Real.pi) - (k₂ : ℝ) * (2 * Real.pi) =
          ((m₂ - k₂ : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [this, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h1
      exact h1
    exact int_eq_of_abs_sub_lt_one (by nlinarith [Real.pi_pos])
  ext idx; fin_cases idx
  · simp [hm1_eq] at hm₁ ⊢; linarith
  · simp [hm2_eq] at hm₂ ⊢; linarith

lemma standardTorus2_fderiv_trans {T2 : RealAnalyticSurface}
    {eT : T2.carrier ≃ₜ Torus2Carrier}
    (heT : ∀ i, ∀ u ∈ T2.target i,
      eT (T2.invFun i u) = ((u 0 : AddCircle (2 * Real.pi)), (u 1 : AddCircle (2 * Real.pi))))
    (i j : T2.idx) {u₀ : Fin 2 → ℝ} (hu₀ : u₀ ∈ T2.transDom i j) :
    fderiv ℝ (T2.trans i j) u₀ = ContinuousLinearMap.id ℝ (Fin 2 → ℝ) := by
  obtain ⟨k₁, k₂, hev⟩ := standardTorus2_trans_local heT i j hu₀
  have hd : HasFDerivAt (fun u : Fin 2 → ℝ => u + ![(k₁ : ℝ) * (2 * Real.pi), (k₂ : ℝ) * (2 * Real.pi)])
      (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) u₀ :=
    (hasFDerivAt_id u₀).add_const _
  have hev' : T2.trans i j =ᶠ[𝓝 u₀]
      fun u => u + ![(k₁ : ℝ) * (2 * Real.pi), (k₂ : ℝ) * (2 * Real.pi)] := by
    filter_upwards [hev] with u hu
    rw [hu]; ext idx; fin_cases idx <;> simp
  exact (hd.congr_of_eventuallyEq hev').fderiv

/-- On a standard Klein bottle `K`, every chart transition `K.trans i j` is locally EITHER
a pure translation `u ↦ ![u 0 + 2π k₁, u 1 + 2π k₂]` OR a glide reflection
`u ↦ ![u 0 + π + 2π k₁, -u 1 + 2π k₂]`. -/
lemma standardKleinBottle_trans_local {K : RealAnalyticSurface}
    {eK : K.carrier ≃ₜ KleinBottleCarrier}
    (heK : ∀ j, ∀ v ∈ K.target j,
      eK (K.invFun j v) =
        Quotient.mk kleinSetoid ((v 0 : AddCircle (2 * Real.pi)), (v 1 : AddCircle (2 * Real.pi))))
    (i j : K.idx) {u₀ : Fin 2 → ℝ} (hu₀ : u₀ ∈ K.transDom i j) :
    (∃ k₁ k₂ : ℤ, ∀ᶠ u in 𝓝 u₀,
      K.trans i j u = ![u 0 + (k₁ : ℝ) * (2 * Real.pi), u 1 + (k₂ : ℝ) * (2 * Real.pi)]) ∨
    (∃ k₁ k₂ : ℤ, ∀ᶠ u in 𝓝 u₀,
      K.trans i j u = ![u 0 + Real.pi + (k₁ : ℝ) * (2 * Real.pi), -u 1 + (k₂ : ℝ) * (2 * Real.pi)]) := by
  have hopen : IsOpen (K.transDom i j) :=
    (K.invFun_cont i).isOpen_inter_preimage (K.target_open i) (K.dom_open j)
  have hcont : ContinuousAt (K.trans i j) u₀ := (K.trans_analytic i j u₀ hu₀).continuousAt
  have hmod : ∀ u ∈ K.transDom i j,
      (∃ k₁ k₂ : ℤ, K.trans i j u 0 - u 0 = (k₁ : ℝ) * (2 * Real.pi) ∧
        K.trans i j u 1 - u 1 = (k₂ : ℝ) * (2 * Real.pi)) ∨
      (∃ k₁ k₂ : ℤ, K.trans i j u 0 - u 0 = Real.pi + (k₁ : ℝ) * (2 * Real.pi) ∧
        K.trans i j u 1 + u 1 = (k₂ : ℝ) * (2 * Real.pi)) := by
    intro u hu
    have hvt : K.trans i j u ∈ K.target j := K.mapsTo_toFun j hu.2
    have heq : eK (K.invFun j (K.trans i j u)) = eK (K.invFun i u) := by
      unfold RealAnalyticManifold.trans; rw [K.left_inv j hu.2]
    rw [heK j _ hvt, heK i _ hu.1] at heq
    have hrel := Quotient.exact heq
    rcases hrel with heq' | hJ
    · left
      obtain ⟨k₁, hk₁⟩ := (modTwoPi_eq_iff_addCircle _ _).mp (congrArg Prod.fst heq')
      obtain ⟨k₂, hk₂⟩ := (modTwoPi_eq_iff_addCircle _ _).mp (congrArg Prod.snd heq')
      exact ⟨k₁, k₂, by linarith, by linarith⟩
    · right
      unfold kleinInvolution at hJ
      have hfst : ((K.trans i j u 0 : AddCircle (2 * Real.pi))) =
          (((u 0 + Real.pi : ℝ) : AddCircle (2 * Real.pi))) := by
        simpa [QuotientAddGroup.mk_add] using congrArg Prod.fst hJ
      have hsnd : ((K.trans i j u 1 : AddCircle (2 * Real.pi))) =
          (((-u 1 : ℝ) : AddCircle (2 * Real.pi))) := by
        simpa [QuotientAddGroup.mk_neg] using congrArg Prod.snd hJ
      obtain ⟨k₁, hk₁⟩ := (modTwoPi_eq_iff_addCircle _ _).mp hfst
      obtain ⟨k₂, hk₂⟩ := (modTwoPi_eq_iff_addCircle _ _).mp hsnd
      exact ⟨k₁, k₂, by linarith, by linarith⟩
  have hcont0 : ContinuousAt (fun u : Fin 2 → ℝ => K.trans i j u 0 - u 0) u₀ :=
    ((continuous_apply 0).continuousAt.comp hcont).sub ((continuous_apply 0).continuousAt)
  rcases hmod u₀ hu₀ with ⟨k₁, k₂, hk₁, hk₂⟩ | ⟨k₁, k₂, hk₁, hk₂⟩
  · left
    refine ⟨k₁, k₂, ?_⟩
    have hcont1 : ContinuousAt (fun u : Fin 2 → ℝ => K.trans i j u 1 - u 1) u₀ :=
      ((continuous_apply 1).continuousAt.comp hcont).sub ((continuous_apply 1).continuousAt)
    have hev0 : ∀ᶠ u in 𝓝 u₀, |(K.trans i j u 0 - u 0) - (k₁ : ℝ) * (2 * Real.pi)| < Real.pi / 2 := by
      have := Metric.tendsto_nhds.mp hcont0.tendsto (Real.pi / 2) (by positivity)
      filter_upwards [this] with u hu; rw [Real.dist_eq, hk₁] at hu; exact hu
    have hev1 : ∀ᶠ u in 𝓝 u₀, |(K.trans i j u 1 - u 1) - (k₂ : ℝ) * (2 * Real.pi)| < Real.pi := by
      have := Metric.tendsto_nhds.mp hcont1.tendsto Real.pi Real.pi_pos
      filter_upwards [this] with u hu; rw [Real.dist_eq, hk₂] at hu; exact hu
    filter_upwards [hopen.mem_nhds hu₀, hev0, hev1] with u hu h0 h1
    rcases hmod u hu with ⟨m₁, m₂, hm₁, hm₂⟩ | ⟨m₁, m₂, hm₁, _⟩
    · rw [hm₁] at h0; rw [hm₂] at h1
      have hm1_eq : m₁ = k₁ := by
        have : (m₁ : ℝ) * (2 * Real.pi) - (k₁ : ℝ) * (2 * Real.pi) =
            ((m₁ - k₁ : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
        rw [this, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h0
        exact int_eq_of_abs_sub_lt_one (by nlinarith [Real.pi_pos])
      have hm2_eq : m₂ = k₂ := by
        have : (m₂ : ℝ) * (2 * Real.pi) - (k₂ : ℝ) * (2 * Real.pi) =
            ((m₂ - k₂ : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
        rw [this, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h1
        exact int_eq_of_abs_sub_lt_one (by nlinarith [Real.pi_pos])
      ext idx; fin_cases idx
      · simp [hm1_eq] at hm₁ ⊢; linarith
      · simp [hm2_eq] at hm₂ ⊢; linarith
    · exfalso
      rw [hm₁] at h0
      have hrew : Real.pi + (m₁ : ℝ) * (2 * Real.pi) - (k₁ : ℝ) * (2 * Real.pi) =
          ((2 * (m₁ - k₁) + 1 : ℤ) : ℝ) * Real.pi := by push_cast; ring
      rw [hrew, abs_mul, abs_of_pos Real.pi_pos] at h0
      exact int_odd_abs_not_lt_one (m₁ - k₁) (by nlinarith [Real.pi_pos])
  · right
    refine ⟨k₁, k₂, ?_⟩
    have hcont1 : ContinuousAt (fun u : Fin 2 → ℝ => K.trans i j u 1 + u 1) u₀ :=
      ((continuous_apply 1).continuousAt.comp hcont).add ((continuous_apply 1).continuousAt)
    have hev0 : ∀ᶠ u in 𝓝 u₀, |(K.trans i j u 0 - u 0) - (Real.pi + (k₁ : ℝ) * (2 * Real.pi))| < Real.pi / 2 := by
      have := Metric.tendsto_nhds.mp hcont0.tendsto (Real.pi / 2) (by positivity)
      filter_upwards [this] with u hu; rw [Real.dist_eq, hk₁] at hu; exact hu
    have hev1 : ∀ᶠ u in 𝓝 u₀, |(K.trans i j u 1 + u 1) - (k₂ : ℝ) * (2 * Real.pi)| < Real.pi := by
      have := Metric.tendsto_nhds.mp hcont1.tendsto Real.pi Real.pi_pos
      filter_upwards [this] with u hu; rw [Real.dist_eq, hk₂] at hu; exact hu
    filter_upwards [hopen.mem_nhds hu₀, hev0, hev1] with u hu h0 h1
    rcases hmod u hu with ⟨m₁, m₂, hm₁, _⟩ | ⟨m₁, m₂, hm₁, hm₂⟩
    · exfalso
      rw [hm₁] at h0
      have hrew : (m₁ : ℝ) * (2 * Real.pi) - (Real.pi + (k₁ : ℝ) * (2 * Real.pi)) =
          ((2 * (m₁ - k₁) - 1 : ℤ) : ℝ) * Real.pi := by push_cast; ring
      rw [hrew, abs_mul, abs_of_pos Real.pi_pos] at h0
      exact int_odd_sub_abs_not_lt_one (m₁ - k₁) (by nlinarith [Real.pi_pos])
    · rw [hm₁] at h0; rw [hm₂] at h1
      have hm1_eq : m₁ = k₁ := by
        have : Real.pi + (m₁ : ℝ) * (2 * Real.pi) - (Real.pi + (k₁ : ℝ) * (2 * Real.pi)) =
            ((m₁ - k₁ : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
        rw [this, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h0
        exact int_eq_of_abs_sub_lt_one (by nlinarith [Real.pi_pos])
      have hm2_eq : m₂ = k₂ := by
        have : (m₂ : ℝ) * (2 * Real.pi) - (k₂ : ℝ) * (2 * Real.pi) =
            ((m₂ - k₂ : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
        rw [this, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h1
        exact int_eq_of_abs_sub_lt_one (by nlinarith [Real.pi_pos])
      ext idx; fin_cases idx
      · simp [hm1_eq] at hm₁ ⊢; linarith
      · simp [hm2_eq] at hm₂ ⊢; linarith

/-! ## 3. Joint real analyticity and construction of the two-parameter families on `T²` and `K` -/

lemma kleinTdot_analyticOn_prod (c : ℝ) :
    AnalyticOnNhd ℝ
      (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
        kleinTdot c (Real.sin (p.1 0)) (Real.sin (p.1 1)) (p.2 0) (p.2 1)) Set.univ := by
  intro p _
  have ha0 : AnalyticAt ℝ (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => q.1 0) p :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) |>.comp (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))).analyticAt p
  have ha1 : AnalyticAt ℝ (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => q.1 1) p :=
    (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2) |>.comp (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))).analyticAt p
  have ht : AnalyticAt ℝ (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => q.2 0) p :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) |>.comp (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))).analyticAt p
  have hx : AnalyticAt ℝ (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => q.2 1) p :=
    (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2) |>.comp (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))).analyticAt p
  have hε : AnalyticAt ℝ (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => Real.sin (q.1 0)) p :=
    Real.analyticAt_sin.comp ha0
  have ha : AnalyticAt ℝ (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => Real.sin (q.1 1)) p :=
    Real.analyticAt_sin.comp ha1
  have hρ : AnalyticAt ℝ (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => Real.sin (q.1 0) * Real.sin (q.1 1)) p :=
    hε.mul ha
  have hsint : AnalyticAt ℝ (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => Real.sin (q.2 0)) p :=
    Real.analyticAt_sin.comp ht
  have hcosx : AnalyticAt ℝ (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => Real.cos (q.2 1)) p :=
    Real.analyticAt_cos.comp hx
  have hsinx : AnalyticAt ℝ (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => Real.sin (q.2 1)) p :=
    Real.analyticAt_sin.comp hx
  have hD : AnalyticAt ℝ (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      kleinD (Real.sin (q.1 0) * Real.sin (q.1 1)) (q.2 0)) p :=
    (hρ.pow 2).add (hsint.pow 2)
  have hM : AnalyticAt ℝ (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      kleinMVal c (Real.sin (q.1 0) * Real.sin (q.1 1)) (q.2 0) (q.2 1)) p :=
    (analyticAt_const.mul hD).sub
      (analyticAt_const.mul
        ((((hρ.pow 2).sub (hsint.pow 2)).mul hcosx).add
          (((analyticAt_const.mul hρ).mul hsint).mul hsinx)))
  exact hD.mul hM

lemma kleinXdot_analyticOn_prod (c : ℝ) :
    AnalyticOnNhd ℝ
      (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
        kleinXdot c (Real.sin (p.1 0)) (Real.sin (p.1 1)) (p.2 0) (p.2 1)) Set.univ := by
  intro p _
  have ha0 : AnalyticAt ℝ (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => q.1 0) p :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) |>.comp (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))).analyticAt p
  have ha1 : AnalyticAt ℝ (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => q.1 1) p :=
    (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2) |>.comp (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))).analyticAt p
  have ht : AnalyticAt ℝ (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => q.2 0) p :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) |>.comp (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))).analyticAt p
  have hx : AnalyticAt ℝ (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => q.2 1) p :=
    (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2) |>.comp (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))).analyticAt p
  have hε : AnalyticAt ℝ (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => Real.sin (q.1 0)) p :=
    Real.analyticAt_sin.comp ha0
  have ha : AnalyticAt ℝ (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => Real.sin (q.1 1)) p :=
    Real.analyticAt_sin.comp ha1
  have hρ : AnalyticAt ℝ (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => Real.sin (q.1 0) * Real.sin (q.1 1)) p :=
    hε.mul ha
  have hsint : AnalyticAt ℝ (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => Real.sin (q.2 0)) p :=
    Real.analyticAt_sin.comp ht
  have hcost : AnalyticAt ℝ (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => Real.cos (q.2 0)) p :=
    Real.analyticAt_cos.comp ht
  have hcosx : AnalyticAt ℝ (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => Real.cos (q.2 1)) p :=
    Real.analyticAt_cos.comp hx
  have hsinx : AnalyticAt ℝ (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => Real.sin (q.2 1)) p :=
    Real.analyticAt_sin.comp hx
  have hF : AnalyticAt ℝ (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => kleinF (q.2 1)) p :=
    (kleinF_analytic _ (mem_univ _)).comp hx
  have hD : AnalyticAt ℝ (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      kleinD (Real.sin (q.1 0) * Real.sin (q.1 1)) (q.2 0)) p :=
    (hρ.pow 2).add (hsint.pow 2)
  have hM : AnalyticAt ℝ (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      kleinMVal c (Real.sin (q.1 0) * Real.sin (q.1 1)) (q.2 0) (q.2 1)) p :=
    (analyticAt_const.mul hD).sub
      (analyticAt_const.mul
        ((((hρ.pow 2).sub (hsint.pow 2)).mul hcosx).add
          (((analyticAt_const.mul hρ).mul hsint).mul hsinx)))
  exact (((analyticAt_const.mul ha).mul hcost).mul hM).add
    ((((analyticAt_const.mul ha).mul hρ).mul hD).mul hF)

lemma kleinVec_analyticOn_prod (c : ℝ) :
    AnalyticOnNhd ℝ
      (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
        ![kleinTdot c (Real.sin (p.1 0)) (Real.sin (p.1 1)) (p.2 0) (p.2 1),
          kleinXdot c (Real.sin (p.1 0)) (Real.sin (p.1 1)) (p.2 0) (p.2 1)]) Set.univ := by
  intro p _
  exact analyticAt_fin2 (kleinTdot_analyticOn_prod c p (mem_univ _))
    (kleinXdot_analyticOn_prod c p (mem_univ _))

lemma kleinTdot_add_int (c ε a t x : ℝ) (k₁ k₂ : ℤ) :
    kleinTdot c ε a (t + (k₁ : ℝ) * (2 * Real.pi)) (x + (k₂ : ℝ) * (2 * Real.pi)) =
      kleinTdot c ε a t x := by
  have ht : ∀ k : ℤ, ∀ s y, kleinTdot c ε a (s + (k : ℝ) * (2 * Real.pi)) y = kleinTdot c ε a s y := by
    intro k
    induction k using Int.induction_on with
    | zero => intros; simp
    | succ n ih =>
      intro s y
      have h1 : s + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) = (s + ((n : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
        push_cast; ring
      rw [h1, kleinTdot_periodic_t, ih]
    | pred n ih =>
      intro s y
      have h1 := kleinTdot_periodic_t c ε a (s + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) y
      have h2 : s + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
          s + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [h2, ih] at h1; exact h1.symm
  have hx : ∀ k : ℤ, ∀ s y, kleinTdot c ε a s (y + (k : ℝ) * (2 * Real.pi)) = kleinTdot c ε a s y := by
    intro k
    induction k using Int.induction_on with
    | zero => intros; simp
    | succ n ih =>
      intro s y
      have h1 : y + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) = (y + ((n : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
        push_cast; ring
      rw [h1, kleinTdot_periodic_x, ih]
    | pred n ih =>
      intro s y
      have h1 := kleinTdot_periodic_x c ε a s (y + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi))
      have h2 : y + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
          y + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [h2, ih] at h1; exact h1.symm
  rw [ht, hx]

lemma kleinXdot_add_int (c ε a t x : ℝ) (k₁ k₂ : ℤ) :
    kleinXdot c ε a (t + (k₁ : ℝ) * (2 * Real.pi)) (x + (k₂ : ℝ) * (2 * Real.pi)) =
      kleinXdot c ε a t x := by
  have ht : ∀ k : ℤ, ∀ s y, kleinXdot c ε a (s + (k : ℝ) * (2 * Real.pi)) y = kleinXdot c ε a s y := by
    intro k
    induction k using Int.induction_on with
    | zero => intros; simp
    | succ n ih =>
      intro s y
      have h1 : s + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) = (s + ((n : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
        push_cast; ring
      rw [h1, kleinXdot_periodic_t, ih]
    | pred n ih =>
      intro s y
      have h1 := kleinXdot_periodic_t c ε a (s + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) y
      have h2 : s + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
          s + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [h2, ih] at h1; exact h1.symm
  have hx : ∀ k : ℤ, ∀ s y, kleinXdot c ε a s (y + (k : ℝ) * (2 * Real.pi)) = kleinXdot c ε a s y := by
    intro k
    induction k using Int.induction_on with
    | zero => intros; simp
    | succ n ih =>
      intro s y
      have h1 : y + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) = (y + ((n : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
        push_cast; ring
      rw [h1, kleinXdot_periodic_x, ih]
    | pred n ih =>
      intro s y
      have h1 := kleinXdot_periodic_x c ε a s (y + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi))
      have h2 : y + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
          y + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [h2, ih] at h1; exact h1.symm
  rw [ht, hx]

lemma sin_add_int_two_pi (x : ℝ) (k : ℤ) : Real.sin (x + (k : ℝ) * (2 * Real.pi)) = Real.sin x := by
  have : x + (k : ℝ) * (2 * Real.pi) = x + (k : ℤ) * (2 * Real.pi) := rfl
  rw [this, Real.sin_add_int_mul_two_pi]

/-- Explicit compact two-parameter real analytic family on `T²` from §2.1 (`c = 1/2`). -/
noncomputable def kleinTorusFamily (T2 : RealAnalyticSurface)
    {eT : T2.carrier ≃ₜ Torus2Carrier}
    (heT : ∀ i, ∀ u ∈ T2.target i,
      eT (T2.invFun i u) = ((u 0 : AddCircle (2 * Real.pi)), (u 1 : AddCircle (2 * Real.pi)))) :
    AnalyticVectorFieldFamily T2.toRealAnalyticManifold T2 where
  localVec _ _ p :=
    ![kleinTdot (1 / 2) (Real.sin (p.1 0)) (Real.sin (p.1 1)) (p.2 0) (p.2 1),
      kleinXdot (1 / 2) (Real.sin (p.1 0)) (Real.sin (p.1 1)) (p.2 0) (p.2 1)]
  analytic _ _ := (kleinVec_analyticOn_prod (1 / 2)).mono (subset_univ _)
  param_compat α β _ a x ha _ := by
    obtain ⟨k₁, k₂, hev⟩ := standardTorus2_trans_local heT α β ha
    have ha' := hev.self_of_nhds
    rw [ha']
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sin_add_int_two_pi]
  surface_compat _ i j a x _ hx := by
    obtain ⟨k₁, k₂, hev⟩ := standardTorus2_trans_local heT i j hx
    have hx' := hev.self_of_nhds
    rw [standardTorus2_fderiv_trans heT i j hx, hx']
    simp only [ContinuousLinearMap.id_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      kleinTdot_add_int, kleinXdot_add_int]

/-- Explicit compact two-parameter real analytic family on the Klein bottle `K` from §2.1 (`c = 1/2`). -/
noncomputable def kleinBottleFamily (T2 K : RealAnalyticSurface)
    {eT : T2.carrier ≃ₜ Torus2Carrier}
    (heT : ∀ i, ∀ u ∈ T2.target i,
      eT (T2.invFun i u) = ((u 0 : AddCircle (2 * Real.pi)), (u 1 : AddCircle (2 * Real.pi))))
    {eK : K.carrier ≃ₜ KleinBottleCarrier}
    (heK : ∀ j, ∀ v ∈ K.target j,
      eK (K.invFun j v) =
        Quotient.mk kleinSetoid ((v 0 : AddCircle (2 * Real.pi)), (v 1 : AddCircle (2 * Real.pi)))) :
    AnalyticVectorFieldFamily T2.toRealAnalyticManifold K where
  localVec _ _ p :=
    ![kleinTdot (1 / 2) (Real.sin (p.1 0)) (Real.sin (p.1 1)) (p.2 0) (p.2 1),
      kleinXdot (1 / 2) (Real.sin (p.1 0)) (Real.sin (p.1 1)) (p.2 0) (p.2 1)]
  analytic _ _ := (kleinVec_analyticOn_prod (1 / 2)).mono (subset_univ _)
  param_compat α β _ a x ha _ := by
    obtain ⟨k₁, k₂, hev⟩ := standardTorus2_trans_local heT α β ha
    have ha' := hev.self_of_nhds
    rw [ha']
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sin_add_int_two_pi]
  surface_compat _ i j a x _ hx := by
    rcases standardKleinBottle_trans_local heK i j hx with ⟨k₁, k₂, hev⟩ | ⟨k₁, k₂, hev⟩
    · have hd : HasFDerivAt (fun u : Fin 2 → ℝ => u + ![(k₁ : ℝ) * (2 * Real.pi), (k₂ : ℝ) * (2 * Real.pi)])
          (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) x :=
        (hasFDerivAt_id x).add_const _
      have hev' : K.trans i j =ᶠ[𝓝 x]
          fun u => u + ![(k₁ : ℝ) * (2 * Real.pi), (k₂ : ℝ) * (2 * Real.pi)] := by
        filter_upwards [hev] with u hu; rw [hu]; ext idx; fin_cases idx <;> simp
      have hfder := (hd.congr_of_eventuallyEq hev').fderiv
      have hx' := hev.self_of_nhds
      rw [hfder, hx']
      simp only [ContinuousLinearMap.id_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        kleinTdot_add_int, kleinXdot_add_int]
    · let L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
        { toFun := fun v => ![v 0, -v 1]
          map_add' := fun u v => by ext idx; fin_cases idx <;> simp [add_comm] <;> ring
          map_smul' := fun r u => by ext idx; fin_cases idx <;> simp
          cont := by
            rw [continuous_pi_iff]; intro idx; fin_cases idx
            · exact continuous_apply 0
            · exact (continuous_apply 1).neg }
      have hd : HasFDerivAt
          (fun u : Fin 2 → ℝ => L u + ![Real.pi + (k₁ : ℝ) * (2 * Real.pi), (k₂ : ℝ) * (2 * Real.pi)])
          L x :=
        (L.hasFDerivAt).add_const _
      have hev' : K.trans i j =ᶠ[𝓝 x]
          fun u => L u + ![Real.pi + (k₁ : ℝ) * (2 * Real.pi), (k₂ : ℝ) * (2 * Real.pi)] := by
        filter_upwards [hev] with u hu; rw [hu]; ext idx; fin_cases idx <;> simp [L] <;> ring
      have hfder := (hd.congr_of_eventuallyEq hev').fderiv
      have hx' := hev.self_of_nhds
      rw [hfder, hx']
      ext idx; fin_cases idx
      · change kleinTdot (1 / 2) (Real.sin (a 0)) (Real.sin (a 1))
            (x 0 + Real.pi + (k₁ : ℝ) * (2 * Real.pi)) (-x 1 + (k₂ : ℝ) * (2 * Real.pi)) =
            kleinTdot (1 / 2) (Real.sin (a 0)) (Real.sin (a 1)) (x 0) (x 1)
        rw [kleinTdot_add_int, kleinTdot_J_inv]
      · change kleinXdot (1 / 2) (Real.sin (a 0)) (Real.sin (a 1))
            (x 0 + Real.pi + (k₁ : ℝ) * (2 * Real.pi)) (-x 1 + (k₂ : ℝ) * (2 * Real.pi)) =
            -kleinXdot (1 / 2) (Real.sin (a 0)) (Real.sin (a 1)) (x 0) (x 1)
        rw [kleinXdot_add_int, kleinXdot_J_anti]

/-! ## 4. Global angular flow `kleinZExt`, `kleinXOfT`, and time-parametrized integral curves -/

/-- Inverse of a strictly increasing continuous circle lift `P` (`P(z + 2π) = P z + 2π`). -/
noncomputable def circleLiftEquiv {P : ℝ → ℝ} (hcont : Continuous P) (hmono : StrictMono P)
    (hper : ∀ z, P (z + 2 * Real.pi) = P z + 2 * Real.pi) : ℝ ≃ ℝ :=
  Equiv.ofBijective P ⟨hmono.injective, fun y => by
    have h2pi : 0 < 2 * Real.pi := by positivity
    set k : ℤ := ⌊(y - P 0) / (2 * Real.pi)⌋
    have hlo : P ((k : ℝ) * (2 * Real.pi)) ≤ y := by
      have h1 : P (0 + (k : ℝ) * (2 * Real.pi)) = P 0 + (k : ℝ) * (2 * Real.pi) :=
        circle_lift_add_int hper k 0
      rw [zero_add] at h1; rw [h1]
      have := (le_div_iff₀ h2pi).mp (Int.floor_le ((y - P 0) / (2 * Real.pi)))
      linarith
    have hhi : y ≤ P (((k + 1 : ℤ) : ℝ) * (2 * Real.pi)) := by
      have h1 : P (0 + ((k + 1 : ℤ) : ℝ) * (2 * Real.pi)) = P 0 + ((k + 1 : ℤ) : ℝ) * (2 * Real.pi) :=
        circle_lift_add_int hper (k + 1) 0
      rw [zero_add] at h1; rw [h1]
      have := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one ((y - P 0) / (2 * Real.pi)))
      push_cast; linarith
    have hab : (k : ℝ) * (2 * Real.pi) ≤ ((k + 1 : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; linarith
    obtain ⟨z, _, hz⟩ := intermediate_value_Icc hab hcont.continuousOn ⟨hlo, hhi⟩
    exact ⟨z, hz⟩⟩

/-- Global extension of `kleinSol c n₀ a z₀ t` to all `t ∈ ℝ` by iterating the circle lift
`kleinP c n₀ a` (using `Equiv.Perm` integer powers). -/
noncomputable def kleinZExt (c : ℝ) (n₀ : ℕ) (a : ℝ) (Pequiv : ℝ ≃ ℝ) (z₀ t : ℝ) : ℝ :=
  kleinSol c n₀ a ((Pequiv ^ ⌊t / (2 * Real.pi)⌋) z₀) (modTwoPi t)

/-- Global `x(t)` coordinate along the Klein angular trajectory starting at `(0, z₀)`. -/
noncomputable def kleinXOfT (c : ℝ) (n₀ : ℕ) (a : ℝ) (Pequiv : ℝ ≃ ℝ) (z₀ t : ℝ) : ℝ :=
  kleinZExt c n₀ a Pequiv z₀ t + ((kleinPrime n₀ + 1 : ℕ) : ℝ) * kleinTheta (kleinRho n₀ a) t

/-- Time elapsed along the Klein ODE from `t = 0` to `t` starting at `(0, z₀)`. -/
noncomputable def kleinSOfT (c : ℝ) (n₀ : ℕ) (a : ℝ) (Pequiv : ℝ ≃ ℝ) (z₀ t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t,
    (kleinTdot c (((kleinPrime n₀ + 1 : ℕ) : ℝ)⁻¹) a τ (kleinXOfT c n₀ a Pequiv z₀ τ))⁻¹

lemma kleinAngularRHS_periodic_t (c : ℝ) (n₀ : ℕ) (a t z : ℝ) :
    kleinAngularRHS c n₀ a (t + 2 * Real.pi) z = kleinAngularRHS c n₀ a t z := by
  unfold kleinAngularRHS
  dsimp only
  rw [kleinD_periodic]
  have hθ : kleinTheta (kleinRho n₀ a) (t + 2 * Real.pi) = kleinTheta (kleinRho n₀ a) t := by
    unfold kleinTheta; rw [Real.sin_add_two_pi]
  rw [hθ]

lemma kleinAngularRHS_add_int_t (c : ℝ) (n₀ : ℕ) (a t z : ℝ) (k : ℤ) :
    kleinAngularRHS c n₀ a (t + (k : ℝ) * (2 * Real.pi)) z = kleinAngularRHS c n₀ a t z := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h1 : t + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) = (t + ((n : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
      push_cast; ring
    rw [h1, kleinAngularRHS_periodic_t, ih]
  | pred n ih =>
    have h1 := kleinAngularRHS_periodic_t c n₀ a (t + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) z
    have h2 : t + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
        t + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    rw [h2, ih] at h1; exact h1.symm

lemma kleinTheta_add_int_two_pi (ρ t : ℝ) (k : ℤ) :
    kleinTheta ρ (t + (k : ℝ) * (2 * Real.pi)) = kleinTheta ρ t := by
  unfold kleinTheta; rw [sin_add_int_two_pi]

lemma kleinTheta_add_pi (ρ t : ℝ) :
    kleinTheta ρ (t + Real.pi) = -kleinTheta ρ t := by
  unfold kleinTheta
  rw [Real.sin_add_pi, neg_div, Real.arctan_neg]; ring

lemma kleinZExt_eq_on_Icc {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (n₀ : ℕ)
    {a : ℝ} (ha : 0 < a) {M₁ : ℝ} (hM1 : 0 < M₁)
    (hH_lip : ∀ z₁ z₂ u, |kleinH c n₀ z₁ u - kleinH c n₀ z₂ u| ≤ M₁ * |z₁ - z₂|)
    (hcontr : 4 * Real.pi * M₁ * a < 1)
    (Pequiv : ℝ ≃ ℝ) (hPeq : ∀ z, Pequiv z = kleinP c n₀ a z)
    (z₀ : ℝ) (k : ℤ) {t : ℝ}
    (ht : t ∈ Icc ((k : ℝ) * (2 * Real.pi)) (((k + 1 : ℤ) : ℝ) * (2 * Real.pi))) :
    kleinZExt c n₀ a Pequiv z₀ t =
      kleinSol c n₀ a ((Pequiv ^ k) z₀) (t - (k : ℝ) * (2 * Real.pi)) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  rcases lt_or_eq_of_le ht.2 with hlt | heq
  · have hfl : ⌊t / (2 * Real.pi)⌋ = k := by
      rw [Int.floor_eq_iff]
      constructor
      · exact (le_div_iff₀ h2pi).mpr ht.1
      · exact (div_lt_iff₀ h2pi).mpr (by push_cast at hlt; exact hlt)
    unfold kleinZExt modTwoPi
    rw [hfl]
  · rw [heq]
    have hfl : ⌊(((k + 1 : ℤ) : ℝ) * (2 * Real.pi)) / (2 * Real.pi)⌋ = k + 1 := by
      rw [mul_div_cancel_right₀ _ (ne_of_gt h2pi), Int.floor_intCast]
    unfold kleinZExt modTwoPi
    rw [hfl, sub_self]
    have h1 := kleinSol_spec hc0 hc1 n₀ ha hM1 hH_lip hcontr ((Pequiv ^ (k + 1)) z₀)
    rw [h1.2.1]
    have hsub : ((k + 1 : ℤ) : ℝ) * (2 * Real.pi) - (k : ℝ) * (2 * Real.pi) = 2 * Real.pi := by
      push_cast; ring
    rw [hsub]
    have hpow : (Pequiv ^ (k + 1)) z₀ = Pequiv ((Pequiv ^ k) z₀) := by
      rw [add_comm, zpow_add, zpow_one]; rfl
    rw [hpow, hPeq]; rfl

lemma kleinZExt_hasDerivAt {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (n₀ : ℕ)
    {a : ℝ} (ha : 0 < a) {M₁ : ℝ} (hM1 : 0 < M₁)
    (hH_lip : ∀ z₁ z₂ u, |kleinH c n₀ z₁ u - kleinH c n₀ z₂ u| ≤ M₁ * |z₁ - z₂|)
    (hcontr : 4 * Real.pi * M₁ * a < 1)
    (Pequiv : ℝ ≃ ℝ) (hPeq : ∀ z, Pequiv z = kleinP c n₀ a z)
    (z₀ t : ℝ) :
    HasDerivAt (kleinZExt c n₀ a Pequiv z₀)
      (kleinAngularRHS c n₀ a t (kleinZExt c n₀ a Pequiv z₀ t)) t := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  set k : ℤ := ⌊t / (2 * Real.pi)⌋
  have hlo : (k : ℝ) * (2 * Real.pi) ≤ t := (le_div_iff₀ h2pi).mp (Int.floor_le _)
  have hhi : t < ((k + 1 : ℤ) : ℝ) * (2 * Real.pi) := by
    have := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (t / (2 * Real.pi)))
    push_cast; linarith
  have hsol_k := kleinSol_spec hc0 hc1 n₀ ha hM1 hH_lip hcontr ((Pequiv ^ k) z₀)
  rcases lt_or_eq_of_le hlo with hlt | heq
  · -- Interior of `[2πk, 2π(k+1)]`:
    have hev : kleinZExt c n₀ a Pequiv z₀ =ᶠ[𝓝 t]
        fun s => kleinSol c n₀ a ((Pequiv ^ k) z₀) (s - (k : ℝ) * (2 * Real.pi)) := by
      have hopen : IsOpen (Ioo ((k : ℝ) * (2 * Real.pi)) (((k + 1 : ℤ) : ℝ) * (2 * Real.pi))) := isOpen_Ioo
      filter_upwards [hopen.mem_nhds ⟨hlt, hhi⟩] with s hs
      exact kleinZExt_eq_on_Icc hc0 hc1 n₀ ha hM1 hH_lip hcontr Pequiv hPeq z₀ k ⟨le_of_lt hs.1, le_of_lt hs.2⟩
    have hmem : t - (k : ℝ) * (2 * Real.pi) ∈ Icc (0 : ℝ) (2 * Real.pi) :=
      ⟨by linarith, by push_cast at hhi; linarith⟩
    have hd1 : HasDerivAt (fun s => kleinSol c n₀ a ((Pequiv ^ k) z₀) (s - (k : ℝ) * (2 * Real.pi)))
        (kleinAngularRHS c n₀ a (t - (k : ℝ) * (2 * Real.pi))
          (kleinSol c n₀ a ((Pequiv ^ k) z₀) (t - (k : ℝ) * (2 * Real.pi)))) t := by
      simpa [Function.comp_def, mul_one] using
        (hsol_k.2.2.2 (t - (k : ℝ) * (2 * Real.pi)) hmem).comp t ((hasDerivAt_id t).sub_const ((k : ℝ) * (2 * Real.pi)))
    have hd2 := hd1.congr_of_eventuallyEq hev
    have heq_t : kleinZExt c n₀ a Pequiv z₀ t =
        kleinSol c n₀ a ((Pequiv ^ k) z₀) (t - (k : ℝ) * (2 * Real.pi)) := hev.self_of_nhds
    have hper : kleinAngularRHS c n₀ a (t - (k : ℝ) * (2 * Real.pi)) (kleinZExt c n₀ a Pequiv z₀ t) =
        kleinAngularRHS c n₀ a t (kleinZExt c n₀ a Pequiv z₀ t) := by
      have := kleinAngularRHS_add_int_t c n₀ a t (kleinZExt c n₀ a Pequiv z₀ t) (-k)
      simpa [sub_eq_add_neg] using this
    rw [← heq_t, hper] at hd2
    exact hd2
  · -- Endpoint `t = 2πk`: match left and right derivatives via `HasDerivWithinAt.union`:
    have hsol_km1 := kleinSol_spec hc0 hc1 n₀ ha hM1 hH_lip hcontr ((Pequiv ^ (k - 1)) z₀)
    have hval : kleinZExt c n₀ a Pequiv z₀ t = (Pequiv ^ k) z₀ := by
      rw [kleinZExt_eq_on_Icc hc0 hc1 n₀ ha hM1 hH_lip hcontr Pequiv hPeq z₀ k ⟨le_of_eq heq, le_of_lt hhi⟩,
        ← heq, sub_self, hsol_k.2.1]
    have hsub0 : t - (k : ℝ) * (2 * Real.pi) = 0 := by linarith
    have hright : HasDerivWithinAt (kleinZExt c n₀ a Pequiv z₀)
        (kleinAngularRHS c n₀ a t (kleinZExt c n₀ a Pequiv z₀ t)) (Ici t) t := by
      have hev : kleinZExt c n₀ a Pequiv z₀ =ᶠ[𝓝[Ici t] t]
          fun s => kleinSol c n₀ a ((Pequiv ^ k) z₀) (s - (k : ℝ) * (2 * Real.pi)) := by
        have hnhds : Ico t (((k + 1 : ℤ) : ℝ) * (2 * Real.pi)) ∈ 𝓝[Ici t] t :=
          Ico_mem_nhdsGE hhi
        filter_upwards [hnhds] with s hs
        exact kleinZExt_eq_on_Icc hc0 hc1 n₀ ha hM1 hH_lip hcontr Pequiv hPeq z₀ k
          ⟨by linarith [hs.1], le_of_lt hs.2⟩
      have hd0 := hsol_k.2.2.2 (t - (k : ℝ) * (2 * Real.pi)) (by rw [hsub0]; exact ⟨le_rfl, by positivity⟩)
      have hd := hd0.comp t ((hasDerivAt_id t).sub_const ((k : ℝ) * (2 * Real.pi)))
      have hd' : HasDerivWithinAt (fun s => kleinSol c n₀ a ((Pequiv ^ k) z₀) (s - (k : ℝ) * (2 * Real.pi)))
          (kleinAngularRHS c n₀ a 0 (kleinSol c n₀ a ((Pequiv ^ k) z₀) 0)) (Ici t) t := by
        rw [hsub0] at hd; simpa [Function.comp_def, mul_one] using hd.hasDerivWithinAt
      have hd'' := hd'.congr_of_eventuallyEq hev (by rw [hval, hsub0, hsol_k.2.1])
      have hper : kleinAngularRHS c n₀ a 0 (kleinSol c n₀ a ((Pequiv ^ k) z₀) 0) =
          kleinAngularRHS c n₀ a t (kleinZExt c n₀ a Pequiv z₀ t) := by
        rw [hval, hsol_k.2.1, ← heq]
        have := kleinAngularRHS_add_int_t c n₀ a 0 ((Pequiv ^ k) z₀) k
        simpa using this.symm
      rwa [hper] at hd''
    have hleft : HasDerivWithinAt (kleinZExt c n₀ a Pequiv z₀)
        (kleinAngularRHS c n₀ a t (kleinZExt c n₀ a Pequiv z₀ t)) (Iic t) t := by
      have hprev_lt : ((k - 1 : ℤ) : ℝ) * (2 * Real.pi) < t := by push_cast; linarith
      have hev : kleinZExt c n₀ a Pequiv z₀ =ᶠ[𝓝[Iic t] t]
          fun s => kleinSol c n₀ a ((Pequiv ^ (k - 1)) z₀) (s - ((k - 1 : ℤ) : ℝ) * (2 * Real.pi)) := by
        have hnhds : Ioc (((k - 1 : ℤ) : ℝ) * (2 * Real.pi)) t ∈ 𝓝[Iic t] t :=
          Ioc_mem_nhdsLE hprev_lt
        filter_upwards [hnhds] with s hs
        have hkp : (((k - 1) + 1 : ℤ) : ℝ) * (2 * Real.pi) = t := by
          have : (k - 1) + 1 = k := by ring
          rw [this]; exact heq
        exact kleinZExt_eq_on_Icc hc0 hc1 n₀ ha hM1 hH_lip hcontr Pequiv hPeq z₀ (k - 1)
          ⟨le_of_lt hs.1, by rw [hkp]; exact hs.2⟩
      have hsub_eq : t - ((k - 1 : ℤ) : ℝ) * (2 * Real.pi) = 2 * Real.pi := by
        rw [← heq]; push_cast; ring
      have hsol_2pi : kleinSol c n₀ a ((Pequiv ^ (k - 1)) z₀) (2 * Real.pi) = (Pequiv ^ k) z₀ := by
        have hpow : (Pequiv ^ k) z₀ = Pequiv ((Pequiv ^ (k - 1)) z₀) := by
          have hk : k = 1 + (k - 1) := by ring
          conv_lhs => rw [hk]
          rw [zpow_add, zpow_one]; rfl
        rw [hpow, hPeq]; rfl
      have hd0 := hsol_km1.2.2.2 (t - ((k - 1 : ℤ) : ℝ) * (2 * Real.pi))
        (by rw [hsub_eq]; exact ⟨by positivity, le_rfl⟩)
      have hd := hd0.comp t ((hasDerivAt_id t).sub_const (((k - 1 : ℤ) : ℝ) * (2 * Real.pi)))
      have hd' : HasDerivWithinAt
          (fun s => kleinSol c n₀ a ((Pequiv ^ (k - 1)) z₀) (s - ((k - 1 : ℤ) : ℝ) * (2 * Real.pi)))
          (kleinAngularRHS c n₀ a (2 * Real.pi) (kleinSol c n₀ a ((Pequiv ^ (k - 1)) z₀) (2 * Real.pi)))
          (Iic t) t := by
        rw [hsub_eq] at hd; simpa [Function.comp_def, mul_one] using hd.hasDerivWithinAt
      have hd'' := hd'.congr_of_eventuallyEq hev (by rw [hval, hsub_eq, hsol_2pi])
      have hper : kleinAngularRHS c n₀ a (2 * Real.pi) (kleinSol c n₀ a ((Pequiv ^ (k - 1)) z₀) (2 * Real.pi)) =
          kleinAngularRHS c n₀ a t (kleinZExt c n₀ a Pequiv z₀ t) := by
        rw [hval, hsol_2pi, ← heq]
        have h1 : kleinAngularRHS c n₀ a (2 * Real.pi) ((Pequiv ^ k) z₀) =
            kleinAngularRHS c n₀ a 0 ((Pequiv ^ k) z₀) := by
          simpa using kleinAngularRHS_periodic_t c n₀ a 0 ((Pequiv ^ k) z₀)
        rw [h1]
        have := kleinAngularRHS_add_int_t c n₀ a 0 ((Pequiv ^ k) z₀) k
        simpa using this.symm
      rwa [hper] at hd''
    have hunion := hleft.union hright
    rw [Iic_union_Ici] at hunion
    exact hasDerivWithinAt_univ.mp hunion

lemma kleinXOfT_hasDerivAt {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (n₀ : ℕ)
    {a : ℝ} (ha : 0 < a) {M₁ : ℝ} (hM1 : 0 < M₁)
    (hH_lip : ∀ z₁ z₂ u, |kleinH c n₀ z₁ u - kleinH c n₀ z₂ u| ≤ M₁ * |z₁ - z₂|)
    (hcontr : 4 * Real.pi * M₁ * a < 1)
    (Pequiv : ℝ ≃ ℝ) (hPeq : ∀ z, Pequiv z = kleinP c n₀ a z)
    (z₀ t : ℝ) :
    HasDerivAt (kleinXOfT c n₀ a Pequiv z₀)
      (kleinXdot c (((kleinPrime n₀ + 1 : ℕ) : ℝ)⁻¹) a t (kleinXOfT c n₀ a Pequiv z₀ t) /
        kleinTdot c (((kleinPrime n₀ + 1 : ℕ) : ℝ)⁻¹) a t (kleinXOfT c n₀ a Pequiv z₀ t)) t := by
  have hρ := kleinRho_pos n₀ ha
  have hdZ := kleinZExt_hasDerivAt hc0 hc1 n₀ ha hM1 hH_lip hcontr Pequiv hPeq z₀ t
  have hdθ := (kleinTheta_hasDerivAt hρ t).const_mul ((kleinPrime n₀ + 1 : ℕ) : ℝ)
  have hdSum := hdZ.add hdθ
  have hrhs := klein_angular_rhs_eq hc0 hc1 n₀ ha t (kleinZExt c n₀ a Pequiv z₀ t)
  dsimp only at hrhs
  have hval : kleinAngularRHS c n₀ a t (kleinZExt c n₀ a Pequiv z₀ t) +
      ((kleinPrime n₀ + 1 : ℕ) : ℝ) * (2 * kleinRho n₀ a * Real.cos t / kleinD (kleinRho n₀ a) t) =
      kleinXdot c (((kleinPrime n₀ + 1 : ℕ) : ℝ)⁻¹) a t (kleinXOfT c n₀ a Pequiv z₀ t) /
        kleinTdot c (((kleinPrime n₀ + 1 : ℕ) : ℝ)⁻¹) a t (kleinXOfT c n₀ a Pequiv z₀ t) := by
    unfold kleinAngularRHS kleinXOfT kleinRho
    linarith [hrhs]
  rw [hval] at hdSum
  exact hdSum

/-- Uniform positive lower and upper bounds on `kleinTdot c ε a t x` over all `(t, x) ∈ ℝ²`. -/
lemma kleinTdot_uniform_bounds {c ε a : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hε : 0 < ε) (ha : 0 < a) :
    ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧
      ∀ t x : ℝ, m ≤ kleinTdot c ε a t x ∧ kleinTdot c ε a t x ≤ M := by
  set ρ : ℝ := ε * a
  have hρ : 0 < ρ := mul_pos hε ha
  have h1mc : 0 < 1 - c := by linarith
  have h1pc : 0 < 1 + c := by linarith
  refine ⟨ρ ^ 4 * (1 - c) ^ 2, (ρ ^ 2 + 1) ^ 2 * (1 + c) ^ 2, by positivity, ?_, fun t x => ?_⟩
  · have h1 : ρ ^ 2 ≤ ρ ^ 2 + 1 := by linarith
    have h2 : ρ ^ 4 ≤ (ρ ^ 2 + 1) ^ 2 := by nlinarith
    have h3 : (1 - c) ^ 2 ≤ (1 + c) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (1 - c), sq_nonneg (ρ ^ 2 + 1)]
  · have hD_lo : ρ ^ 2 ≤ kleinD ρ t := by unfold kleinD; nlinarith [sq_nonneg (Real.sin t)]
    have hD_hi : kleinD ρ t ≤ ρ ^ 2 + 1 := by
      unfold kleinD
      have hs : Real.sin t ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq t, sq_nonneg (Real.cos t)]
      linarith
    have hM_eq := kleinMVal_eq_D_div_K (c := c) hρ t x
    have hcos_lo : -1 ≤ Real.cos (x - kleinTheta ρ t) := Real.neg_one_le_cos _
    have hcos_hi : Real.cos (x - kleinTheta ρ t) ≤ 1 := Real.cos_le_one _
    have hK_val : kleinK c (x - kleinTheta ρ t) = (1 + c ^ 2 - 2 * c * Real.cos (x - kleinTheta ρ t))⁻¹ := by
      unfold kleinK; rfl
    have hden_lo : (1 - c) ^ 2 ≤ 1 + c ^ 2 - 2 * c * Real.cos (x - kleinTheta ρ t) := by nlinarith
    have hden_hi : 1 + c ^ 2 - 2 * c * Real.cos (x - kleinTheta ρ t) ≤ (1 + c) ^ 2 := by nlinarith
    have hT_eq : kleinTdot c ε a t x = kleinD ρ t ^ 2 * (1 + c ^ 2 - 2 * c * Real.cos (x - kleinTheta ρ t)) := by
      unfold kleinTdot; change kleinD ρ t * kleinMVal c ρ t x = _
      rw [hM_eq, hK_val, div_inv_eq_mul]; ring
    rw [hT_eq]
    have hD_nn : 0 ≤ kleinD ρ t := le_of_lt (kleinD_pos hρ t)
    constructor
    · have hD2 : ρ ^ 4 ≤ kleinD ρ t ^ 2 := by nlinarith
      nlinarith [sq_nonneg (1 - c)]
    · have hD2 : kleinD ρ t ^ 2 ≤ (ρ ^ 2 + 1) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (1 + c)]

/-- `kleinSOfT z₀ : ℝ → ℝ` is a strictly increasing `C¹` bijection `ℝ ≃ ℝ` with derivative
`1 / kleinTdot`. -/
lemma kleinSOfT_bijective {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (n₀ : ℕ)
    {a : ℝ} (ha : 0 < a) {M₁ : ℝ} (hM1 : 0 < M₁)
    (hH_lip : ∀ z₁ z₂ u, |kleinH c n₀ z₁ u - kleinH c n₀ z₂ u| ≤ M₁ * |z₁ - z₂|)
    (hcontr : 4 * Real.pi * M₁ * a < 1)
    (Pequiv : ℝ ≃ ℝ) (hPeq : ∀ z, Pequiv z = kleinP c n₀ a z) (z₀ : ℝ) :
    (∀ t, HasDerivAt (kleinSOfT c n₀ a Pequiv z₀)
      (kleinTdot c (((kleinPrime n₀ + 1 : ℕ) : ℝ)⁻¹) a t (kleinXOfT c n₀ a Pequiv z₀ t))⁻¹ t) ∧
    StrictMono (kleinSOfT c n₀ a Pequiv z₀) ∧
    Function.Bijective (kleinSOfT c n₀ a Pequiv z₀) := by
  have hε : 0 < (((kleinPrime n₀ + 1 : ℕ) : ℝ)⁻¹) := inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos _))
  have hX_cont : Continuous (kleinXOfT c n₀ a Pequiv z₀) :=
    continuous_iff_continuousAt.mpr fun t =>
      (kleinXOfT_hasDerivAt hc0 hc1 n₀ ha hM1 hH_lip hcontr Pequiv hPeq z₀ t).continuousAt
  have htdot_cont : Continuous (fun τ =>
      (kleinTdot c (((kleinPrime n₀ + 1 : ℕ) : ℝ)⁻¹) a τ (kleinXOfT c n₀ a Pequiv z₀ τ))⁻¹) :=
    ((kleinTdot_continuous c _ a).comp (continuous_id.prodMk hX_cont)).inv₀
      (fun τ => ne_of_gt (kleinTdot_pos hc0 hc1 hε ha τ _))
  have hd : ∀ t, HasDerivAt (kleinSOfT c n₀ a Pequiv z₀)
      (kleinTdot c (((kleinPrime n₀ + 1 : ℕ) : ℝ)⁻¹) a t (kleinXOfT c n₀ a Pequiv z₀ t))⁻¹ t := fun t =>
    intervalIntegral.integral_hasDerivAt_right
      (htdot_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 t)
      (htdot_cont.stronglyMeasurableAtFilter _ _) htdot_cont.continuousAt
  have hmono : StrictMono (kleinSOfT c n₀ a Pequiv z₀) :=
    strictMono_of_deriv_pos fun t => by
      rw [(hd t).deriv]; exact inv_pos.mpr (kleinTdot_pos hc0 hc1 hε ha t _)
  obtain ⟨m, M, hm, hmM, hbounds⟩ := kleinTdot_uniform_bounds hc0 hc1 hε ha
  have hM_pos : 0 < M := lt_of_lt_of_le hm hmM
  have hS_cont : Continuous (kleinSOfT c n₀ a Pequiv z₀) :=
    continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hsurj : Function.Surjective (kleinSOfT c n₀ a Pequiv z₀) := by
    intro y
    set R := M * (|y| + 1)
    have hR_pos : 0 < R := by positivity
    have hhi : y ≤ kleinSOfT c n₀ a Pequiv z₀ R := by
      have h1 : (∫ _ in (0 : ℝ)..R, (M : ℝ)⁻¹) ≤ kleinSOfT c n₀ a Pequiv z₀ R := by
        refine intervalIntegral.integral_mono_on (le_of_lt hR_pos) intervalIntegrable_const
          (htdot_cont.intervalIntegrable (μ := MeasureTheory.volume) _ _) fun τ _ => ?_
        exact inv_anti₀ (kleinTdot_pos hc0 hc1 hε ha τ _) (hbounds τ _).2
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
      have hMR : R * M⁻¹ = |y| + 1 := by dsimp only [R]; field_simp [ne_of_gt hM_pos]
      rw [hMR] at h1
      linarith [le_abs_self y]
    have hlo : kleinSOfT c n₀ a Pequiv z₀ (-R) ≤ y := by
      have h1 : (∫ _ in (-R)..(0 : ℝ), (M : ℝ)⁻¹) ≤
          ∫ τ in (-R)..(0 : ℝ),
            (kleinTdot c (((kleinPrime n₀ + 1 : ℕ) : ℝ)⁻¹) a τ (kleinXOfT c n₀ a Pequiv z₀ τ))⁻¹ := by
        refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
          (htdot_cont.intervalIntegrable (μ := MeasureTheory.volume) _ _) fun τ _ => ?_
        exact inv_anti₀ (kleinTdot_pos hc0 hc1 hε ha τ _) (hbounds τ _).2
      rw [intervalIntegral.integral_const, smul_eq_mul, zero_sub, neg_neg] at h1
      have hMR : R * M⁻¹ = |y| + 1 := by dsimp only [R]; field_simp [ne_of_gt hM_pos]
      rw [hMR] at h1
      unfold kleinSOfT
      rw [intervalIntegral.integral_symm]
      linarith [neg_abs_le y]
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc (by linarith : -R ≤ R) hS_cont.continuousOn ⟨hlo, hhi⟩
    exact ⟨t, ht⟩
  exact ⟨hd, hmono, hmono.injective, hsurj⟩

lemma kleinZExt_add_two_pi {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (n₀ : ℕ)
    {a : ℝ} (ha : 0 < a) {M₁ : ℝ} (hM1 : 0 < M₁)
    (hH_lip : ∀ z₁ z₂ u, |kleinH c n₀ z₁ u - kleinH c n₀ z₂ u| ≤ M₁ * |z₁ - z₂|)
    (hcontr : 4 * Real.pi * M₁ * a < 1)
    (Pequiv : ℝ ≃ ℝ) (hPeq : ∀ z, Pequiv z = kleinP c n₀ a z)
    (hPper : ∀ z, kleinP c n₀ a (z + 2 * Real.pi) = kleinP c n₀ a z + 2 * Real.pi)
    (z₀ t : ℝ) :
    kleinZExt c n₀ a Pequiv (z₀ + 2 * Real.pi) t = kleinZExt c n₀ a Pequiv z₀ t + 2 * Real.pi := by
  have hPequiv_per : ∀ k : ℤ, ∀ z, (Pequiv ^ k) (z + 2 * Real.pi) = (Pequiv ^ k) z + 2 * Real.pi := by
    intro k
    induction k using Int.induction_on with
    | zero => intro z; simp
    | succ n ih =>
      intro z
      have hpow : ∀ w, (Pequiv ^ ((n : ℤ) + 1)) w = Pequiv ((Pequiv ^ (n : ℤ)) w) := fun w => by
        rw [add_comm, zpow_add, zpow_one]; rfl
      rw [hpow, hpow, ih, hPeq, hPeq, hPper]
    | pred n ih =>
      intro z
      apply Pequiv.injective
      have hstep : ∀ w, Pequiv ((Pequiv ^ (-(n : ℤ) - 1)) w) = (Pequiv ^ (-(n : ℤ))) w := fun w => by
        have : Pequiv ((Pequiv ^ (-(n : ℤ) - 1)) w) = (Pequiv ^ (1 + (-(n : ℤ) - 1))) w := by
          rw [zpow_add, zpow_one]; rfl
        rw [this]; congr 2; ring
      rw [hstep, ih, hPeq, hPper, ← hPeq, hstep]
  unfold kleinZExt
  rw [hPequiv_per]
  have hmem := modTwoPi_mem t
  exact kleinSol_add_two_pi hc0 hc1 n₀ ha hM1 hH_lip hcontr _ (modTwoPi t) ⟨hmem.1, le_of_lt hmem.2⟩

lemma kleinZExt_strictMono_z0 {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (n₀ : ℕ)
    {a : ℝ} (ha : 0 < a) {M₁ : ℝ} (hM1 : 0 < M₁)
    (hH_lip : ∀ z₁ z₂ u, |kleinH c n₀ z₁ u - kleinH c n₀ z₂ u| ≤ M₁ * |z₁ - z₂|)
    (hcontr : 4 * Real.pi * M₁ * a < 1)
    (Pequiv : ℝ ≃ ℝ) (hPeq : ∀ z, Pequiv z = kleinP c n₀ a z)
    (hPmono : StrictMono (kleinP c n₀ a)) (t : ℝ) :
    StrictMono (fun z₀ => kleinZExt c n₀ a Pequiv z₀ t) := by
  have hPequiv_mono : ∀ k : ℤ, StrictMono (Pequiv ^ k) := by
    intro k
    induction k using Int.induction_on with
    | zero => intro x y hxy; simpa using hxy
    | succ n ih =>
      intro x y hxy
      have hpow : ∀ w, (Pequiv ^ ((n : ℤ) + 1)) w = Pequiv ((Pequiv ^ (n : ℤ)) w) := fun w => by
        rw [add_comm, zpow_add, zpow_one]; rfl
      rw [hpow, hpow, hPeq, hPeq]
      exact hPmono (ih hxy)
    | pred n ih =>
      intro x y hxy
      by_contra hnot
      push_neg at hnot
      have h1 : Pequiv ((Pequiv ^ (-(n : ℤ) - 1)) y) ≤ Pequiv ((Pequiv ^ (-(n : ℤ) - 1)) x) := by
        rw [hPeq, hPeq]; exact hPmono.monotone hnot
      have hstep : ∀ w, Pequiv ((Pequiv ^ (-(n : ℤ) - 1)) w) = (Pequiv ^ (-(n : ℤ))) w := fun w => by
        have : Pequiv ((Pequiv ^ (-(n : ℤ) - 1)) w) = (Pequiv ^ (1 + (-(n : ℤ) - 1))) w := by
          rw [zpow_add, zpow_one]; rfl
        rw [this]; congr 2; ring
      rw [hstep, hstep] at h1
      exact not_lt_of_ge h1 (ih hxy)
  -- `kleinSol z₀ s` is strictly increasing in `z₀` for every `s ∈ [0, 2π]`:
  have hsol_mono : ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi),
      StrictMono (fun z₀ => kleinSol c n₀ a z₀ s) := by
    intro s hs z₁ z₂ hlt
    have h1 := kleinSol_spec hc0 hc1 n₀ ha hM1 hH_lip hcontr z₁
    have h2 := kleinSol_spec hc0 hc1 n₀ ha hM1 hH_lip hcontr z₂
    by_contra hge
    push_neg at hge
    -- By IVT on `r ↦ kleinSol z₂ r - kleinSol z₁ r` on `[0, s]`, there is `r₀ ∈ [0, s]` with equality:
    have hcont_d : Continuous (fun r => kleinSol c n₀ a z₂ r - kleinSol c n₀ a z₁ r) := h2.1.sub h1.1
    have hd0 : 0 < kleinSol c n₀ a z₂ 0 - kleinSol c n₀ a z₁ 0 := by rw [h1.2.1, h2.2.1]; linarith
    have hds : kleinSol c n₀ a z₂ s - kleinSol c n₀ a z₁ s ≤ 0 := by linarith
    obtain ⟨r₀, hr₀, heq0⟩ := intermediate_value_Icc' hs.1 hcont_d.continuousOn ⟨hds, le_of_lt hd0⟩
    have heq_r₀ : kleinSol c n₀ a z₂ r₀ = kleinSol c n₀ a z₁ r₀ := sub_eq_zero.mp heq0
    -- Backward uniqueness on `[0, 2π]` via `kleinSol_unique_on_Icc` (applied to `r₀`? Wait: use `z₁, z₂` directly on `[r₀, 2π]`? No, use Grönwall backwards or check `kleinP z₁ < kleinP z₂`!):
    -- Actually, apply `kleinSol_unique_on_Icc` backwards? No: if `f r = kleinSol z₂ r - kleinSol z₁ r` vanishes at `r₀`,
    -- then on `[0, r₀]` `|f r| ≤ ∫_{r}^{r₀} a M₁ (2ρ/D) |f τ| dτ ≤ (4π M₁ a) * sup |f|`, so `sup |f| = 0`!
    set I : Set ℝ := Icc 0 r₀
    have hcompI : IsCompact I := isCompact_Icc
    have hneI : I.Nonempty := ⟨0, ⟨le_rfl, hr₀.1⟩⟩
    obtain ⟨rstar, hrstar, hmax⟩ := hcompI.exists_isMaxOn hneI hcont_d.abs.continuousOn
    set B : ℝ := |kleinSol c n₀ a z₂ rstar - kleinSol c n₀ a z₁ rstar|
    have hB_le : B ≤ (4 * Real.pi * M₁ * a) * B := by
      have hsub1 := h2.2.2.1 r₀ ⟨hr₀.1, le_trans hr₀.2 hs.2⟩
      have hsub2 := h1.2.2.1 r₀ ⟨hr₀.1, le_trans hr₀.2 hs.2⟩
      have hsub3 := h2.2.2.1 rstar ⟨hrstar.1, le_trans hrstar.2 (le_trans hr₀.2 hs.2)⟩
      have hsub4 := h1.2.2.1 rstar ⟨hrstar.1, le_trans hrstar.2 (le_trans hr₀.2 hs.2)⟩
      have hc2 := kleinAngularRHS_continuous_comp hc0 hc1 n₀ ha h2.1
      have hc1' := kleinAngularRHS_continuous_comp hc0 hc1 n₀ ha h1.1
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
        (hc2.intervalIntegrable (μ := MeasureTheory.volume) 0 rstar)
        (hc2.intervalIntegrable (μ := MeasureTheory.volume) rstar r₀)
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
        (hc1'.intervalIntegrable (μ := MeasureTheory.volume) 0 rstar)
        (hc1'.intervalIntegrable (μ := MeasureTheory.volume) rstar r₀)
      have hdiff_eq : kleinSol c n₀ a z₂ rstar - kleinSol c n₀ a z₁ rstar =
          -(∫ τ in rstar..r₀, (kleinAngularRHS c n₀ a τ (kleinSol c n₀ a z₂ τ) -
            kleinAngularRHS c n₀ a τ (kleinSol c n₀ a z₁ τ))) := by
        rw [intervalIntegral.integral_sub (hc2.intervalIntegrable (μ := MeasureTheory.volume) _ _)
          (hc1'.intervalIntegrable (μ := MeasureTheory.volume) _ _)]
        linarith
      have hρ := kleinRho_pos n₀ ha
      have hw_cont : Continuous (fun τ => (a * M₁ * B) * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) τ)) :=
        continuous_const.mul (continuous_const.div (continuous_const.add (Real.continuous_sin.pow 2))
          (fun τ => ne_of_gt (kleinD_pos hρ τ)))
      have hB_nn : 0 ≤ B := abs_nonneg _
      calc B = |∫ τ in rstar..r₀, (kleinAngularRHS c n₀ a τ (kleinSol c n₀ a z₂ τ) -
              kleinAngularRHS c n₀ a τ (kleinSol c n₀ a z₁ τ))| := by dsimp only [B]; rw [hdiff_eq, abs_neg]
        _ ≤ ∫ τ in rstar..r₀, |kleinAngularRHS c n₀ a τ (kleinSol c n₀ a z₂ τ) -
              kleinAngularRHS c n₀ a τ (kleinSol c n₀ a z₁ τ)| :=
            intervalIntegral.abs_integral_le_integral_abs hrstar.2
        _ ≤ ∫ τ in rstar..r₀, (a * M₁ * B) * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) τ) := by
            refine intervalIntegral.integral_mono_on hrstar.2
              ((hc2.sub hc1').abs.intervalIntegrable (μ := MeasureTheory.volume) _ _)
              (hw_cont.intervalIntegrable (μ := MeasureTheory.volume) _ _) fun τ hτ => ?_
            unfold kleinAngularRHS; dsimp only
            rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg (le_of_lt ha)
              (div_nonneg (show 0 ≤ 2 * kleinRho n₀ a by positivity) (le_of_lt (kleinD_pos hρ τ))))]
            have hτI : τ ∈ I := ⟨le_trans hrstar.1 hτ.1, hτ.2⟩
            have hlip := le_trans
              (hH_lip (kleinSol c n₀ a z₂ τ) (kleinSol c n₀ a z₁ τ) (kleinTheta (kleinRho n₀ a) τ))
              (mul_le_mul_of_nonneg_left (hmax hτI) (le_of_lt hM1))
            have hmul := mul_le_mul_of_nonneg_left hlip (mul_nonneg (le_of_lt ha)
              (div_nonneg (show 0 ≤ 2 * kleinRho n₀ a by positivity) (le_of_lt (kleinD_pos hρ τ))))
            linarith
        _ = (a * M₁ * B) * ∫ τ in rstar..r₀, (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) τ) :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ (a * M₁ * B) * (4 * Real.pi) := by
            have hnonneg : ∀ τ, 0 ≤ 2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) τ := fun τ =>
              div_nonneg (show 0 ≤ 2 * kleinRho n₀ a by positivity) (le_of_lt (kleinD_pos hρ τ))
            have hw_c : Continuous (fun τ => 2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) τ) :=
              continuous_const.div (continuous_const.add (Real.continuous_sin.pow 2))
                (fun τ => ne_of_gt (kleinD_pos hρ τ))
            have h1 : 0 ≤ ∫ τ in (0 : ℝ)..rstar, (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) τ) :=
              intervalIntegral.integral_nonneg hrstar.1 (fun τ _ => hnonneg τ)
            have h2 := intervalIntegral.integral_add_adjacent_intervals
              (hw_c.intervalIntegrable (μ := MeasureTheory.volume) 0 rstar)
              (hw_c.intervalIntegrable (μ := MeasureTheory.volume) rstar r₀)
            have h3 := integral_weight_le_four_pi hρ ⟨hr₀.1, le_trans hr₀.2 hs.2⟩
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (4 * Real.pi * M₁ * a) * B := by ring
    have hB0 : B = 0 := by nlinarith [abs_nonneg (kleinSol c n₀ a z₂ rstar - kleinSol c n₀ a z₁ rstar)]
    have h0le : |kleinSol c n₀ a z₂ 0 - kleinSol c n₀ a z₁ 0| ≤ B := hmax ⟨le_rfl, hr₀.1⟩
    rw [hB0, abs_nonpos_iff] at h0le
    linarith
  intro z₁ z₂ hlt
  unfold kleinZExt
  have hmem := modTwoPi_mem t
  exact hsol_mono (modTwoPi t) ⟨hmem.1, le_of_lt hmem.2⟩ (hPequiv_mono _ hlt)

lemma kleinSol_continuous_joint {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (n₀ : ℕ)
    {a : ℝ} (ha : 0 < a) {M₁ : ℝ} (hM1 : 0 < M₁)
    (hH_lip : ∀ z₁ z₂ u, |kleinH c n₀ z₁ u - kleinH c n₀ z₂ u| ≤ M₁ * |z₁ - z₂|)
    (hcontr : 4 * Real.pi * M₁ * a < 1) :
    ContinuousOn (fun p : ℝ × ℝ => kleinSol c n₀ a p.1 p.2) (Set.univ ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
  intro ⟨z₀, t₀⟩ ⟨_, ht₀⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hsol0 := kleinSol_spec hc0 hc1 n₀ ha hM1 hH_lip hcontr z₀
  obtain ⟨δt, hδt_pos, hδt⟩ := Metric.continuousAt_iff.mp hsol0.1.continuousAt (ε / 2) (half_pos hε)
  set C := (1 - 4 * Real.pi * M₁ * a)⁻¹
  have hC_pos : 0 < C := inv_pos.mpr (by linarith)
  refine ⟨min δt (ε / (2 * C)), lt_min hδt_pos (by positivity), fun ⟨z, t⟩ ⟨_, ht⟩ hdist => ?_⟩
  have hdz : |z - z₀| < ε / (2 * C) := by
    have h1 : dist z z₀ ≤ dist (z, t) (z₀, t₀) := le_max_left _ _
    rw [Real.dist_eq] at h1
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le hdist (min_le_right _ _))
  have hdt : dist t t₀ < δt :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hdist (min_le_left _ _))
  have hsol := kleinSol_spec hc0 hc1 n₀ ha hM1 hH_lip hcontr z
  have hu := kleinSol_unique_on_Icc hc0 hc1 n₀ ha hM1 hH_lip hcontr (by positivity) le_rfl
    hsol.1.continuousOn hsol0.1.continuousOn
    (fun r hr => by rw [hsol.2.1]; exact hsol.2.2.1 r hr)
    (fun r hr => by rw [hsol0.2.1]; exact hsol0.2.2.1 r hr) t ht
  rw [hsol.2.1, hsol0.2.1] at hu
  have hpart1 : |kleinSol c n₀ a z t - kleinSol c n₀ a z₀ t| < ε / 2 := by
    have h1 : |z - z₀| / (1 - 4 * Real.pi * M₁ * a) = C * |z - z₀| := by dsimp only [C]; ring
    rw [h1] at hu
    have h2 : C * |z - z₀| < C * (ε / (2 * C)) := mul_lt_mul_of_pos_left hdz hC_pos
    have h3 : C * (ε / (2 * C)) = ε / 2 := by field_simp [ne_of_gt hC_pos]
    linarith
  have hpart2 : |kleinSol c n₀ a z₀ t - kleinSol c n₀ a z₀ t₀| < ε / 2 := by
    simpa [Real.dist_eq] using hδt hdt
  rw [Real.dist_eq]
  calc |kleinSol c n₀ a z t - kleinSol c n₀ a z₀ t₀|
      = |(kleinSol c n₀ a z t - kleinSol c n₀ a z₀ t) +
          (kleinSol c n₀ a z₀ t - kleinSol c n₀ a z₀ t₀)| := by ring_nf
    _ ≤ |kleinSol c n₀ a z t - kleinSol c n₀ a z₀ t| +
          |kleinSol c n₀ a z₀ t - kleinSol c n₀ a z₀ t₀| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hpart1 hpart2
    _ = ε := add_halves ε

lemma kleinZExt_continuous_joint_Icc0_2pi {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (n₀ : ℕ)
    {a : ℝ} (ha : 0 < a) {M₁ : ℝ} (hM1 : 0 < M₁)
    (hH_lip : ∀ z₁ z₂ u, |kleinH c n₀ z₁ u - kleinH c n₀ z₂ u| ≤ M₁ * |z₁ - z₂|)
    (hcontr : 4 * Real.pi * M₁ * a < 1)
    (Pequiv : ℝ ≃ ℝ) (hPeq : ∀ z, Pequiv z = kleinP c n₀ a z) :
    ContinuousOn (fun p : ℝ × ℝ => kleinZExt c n₀ a Pequiv p.1 p.2)
      (Set.univ ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
  refine (kleinSol_continuous_joint hc0 hc1 n₀ ha hM1 hH_lip hcontr).congr ?_
  rintro ⟨z, t⟩ ⟨_, ht⟩
  have h := kleinZExt_eq_on_Icc hc0 hc1 n₀ ha hM1 hH_lip hcontr Pequiv hPeq z 0
    (by simpa using ht)
  simpa using h

/-- `J`-equivariance on `[0, π]`: `kleinXOfT z₀ (t + π) = -kleinXOfT (kleinR z₀) t`! -/
lemma kleinXOfT_shift_pi {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (n₀ : ℕ)
    {a : ℝ} (ha : 0 < a) {M₁ : ℝ} (hM1 : 0 < M₁)
    (hH_lip : ∀ z₁ z₂ u, |kleinH c n₀ z₁ u - kleinH c n₀ z₂ u| ≤ M₁ * |z₁ - z₂|)
    (hcontr : 4 * Real.pi * M₁ * a < 1)
    (Pequiv : ℝ ≃ ℝ) (hPeq : ∀ z, Pequiv z = kleinP c n₀ a z)
    (z₀ : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) Real.pi) :
    kleinXOfT c n₀ a Pequiv z₀ (t + Real.pi) = -kleinXOfT c n₀ a Pequiv (kleinR c n₀ a z₀) t := by
  have h1 := kleinSol_spec hc0 hc1 n₀ ha hM1 hH_lip hcontr z₀
  have h2 := kleinSol_spec hc0 hc1 n₀ ha hM1 hH_lip hcontr (kleinR c n₀ a z₀)
  -- Show `w(s) := -kleinSol z₀ (s + π)` solves the same Picard integral equation on `[0, π]` as `kleinSol (R z₀)`:
  let w : ℝ → ℝ := fun s => -kleinSol c n₀ a z₀ (s + Real.pi)
  have hw0 : w 0 = kleinR c n₀ a z₀ := by dsimp only [w]; rw [zero_add]; rfl
  have hw_cont : ContinuousOn w (Icc 0 Real.pi) :=
    (h1.1.comp (continuous_id.add continuous_const)).neg.continuousOn
  have hw_eq : ∀ r ∈ Icc (0 : ℝ) Real.pi,
      w r = w 0 + ∫ s in (0 : ℝ)..r, kleinAngularRHS c n₀ a s (w s) := by
    intro r hr
    have hd : ∀ s ∈ Icc (0 : ℝ) Real.pi,
        HasDerivAt w (kleinAngularRHS c n₀ a s (w s)) s := by
      intro s hs
      have hs_mem : s + Real.pi ∈ Icc (0 : ℝ) (2 * Real.pi) :=
        ⟨by linarith [hs.1, Real.pi_pos], by linarith [hs.2]⟩
      have hd1 : HasDerivAt w
          (-kleinAngularRHS c n₀ a (s + Real.pi) (kleinSol c n₀ a z₀ (s + Real.pi))) s := by
        have hcomp := (h1.2.2.2 (s + Real.pi) hs_mem).comp s ((hasDerivAt_id' s).add_const Real.pi)
        have hneg : HasDerivAt (fun x => -kleinSol c n₀ a z₀ (x + Real.pi))
            (-(kleinAngularRHS c n₀ a (s + Real.pi) (kleinSol c n₀ a z₀ (s + Real.pi)) * 1)) s :=
          hcomp.neg
        rw [mul_one] at hneg
        exact hneg
      have hval_eq : -kleinAngularRHS c n₀ a (s + Real.pi) (kleinSol c n₀ a z₀ (s + Real.pi)) =
          kleinAngularRHS c n₀ a s (w s) := by
        unfold kleinAngularRHS w; dsimp only
        rw [kleinD_shift_pi, kleinTheta_add_pi]
        have hH_odd : kleinH c n₀ (kleinSol c n₀ a z₀ (s + Real.pi)) (-kleinTheta (kleinRho n₀ a) s) =
            -kleinH c n₀ (-kleinSol c n₀ a z₀ (s + Real.pi)) (kleinTheta (kleinRho n₀ a) s) := by
          unfold kleinH
          have h1' : kleinSol c n₀ a z₀ (s + Real.pi) +
              ((kleinPrime n₀ + 1 : ℕ) : ℝ) * -kleinTheta (kleinRho n₀ a) s =
              -(-kleinSol c n₀ a z₀ (s + Real.pi) +
                ((kleinPrime n₀ + 1 : ℕ) : ℝ) * kleinTheta (kleinRho n₀ a) s) := by ring
          have h2' : kleinSol c n₀ a z₀ (s + Real.pi) +
              (kleinPrime n₀ : ℝ) * -kleinTheta (kleinRho n₀ a) s =
              -(-kleinSol c n₀ a z₀ (s + Real.pi) +
                (kleinPrime n₀ : ℝ) * kleinTheta (kleinRho n₀ a) s) := by ring
          rw [h1', h2', kleinF_odd, kleinK_even]; ring
        rw [hH_odd]; ring
      rwa [hval_eq] at hd1
    have hcont_rhs := kleinAngularRHS_continuousOn_comp hc0 hc1 n₀ ha hw_cont
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hd s (by
        rw [Set.uIcc_of_le hr.1] at hs; exact ⟨hs.1, le_trans hs.2 hr.2⟩))
      ((hcont_rhs.mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1)
    linarith
  have huniq := kleinSol_unique_on_Icc hc0 hc1 n₀ ha hM1 hH_lip hcontr (le_of_lt Real.pi_pos)
    (by linarith [Real.pi_pos] : Real.pi ≤ 2 * Real.pi)
    hw_cont (h2.1.continuousOn) hw_eq
    (fun r hr => by rw [h2.2.1]; exact h2.2.2.1 r ⟨hr.1, by linarith [hr.2, Real.pi_pos]⟩) t ht
  rw [hw0, h2.2.1, sub_self, abs_zero, zero_div, abs_nonpos_iff, sub_eq_zero] at huniq
  have hZ1 : kleinZExt c n₀ a Pequiv z₀ (t + Real.pi) = kleinSol c n₀ a z₀ (t + Real.pi) := by
    have := kleinZExt_eq_on_Icc hc0 hc1 n₀ ha hM1 hH_lip hcontr Pequiv hPeq z₀ 0
      (show t + Real.pi ∈ Icc ((0 : ℤ) * (2 * Real.pi)) (((0 + 1 : ℤ) : ℝ) * (2 * Real.pi)) by
        simp; constructor <;> linarith [ht.1, ht.2, Real.pi_pos])
    simpa using this
  have hZ2 : kleinZExt c n₀ a Pequiv (kleinR c n₀ a z₀) t = kleinSol c n₀ a (kleinR c n₀ a z₀) t := by
    have := kleinZExt_eq_on_Icc hc0 hc1 n₀ ha hM1 hH_lip hcontr Pequiv hPeq (kleinR c n₀ a z₀) 0
      (show t ∈ Icc ((0 : ℤ) * (2 * Real.pi)) (((0 + 1 : ℤ) : ℝ) * (2 * Real.pi)) by
        simp; constructor <;> linarith [ht.1, ht.2, Real.pi_pos])
    simpa using this
  unfold kleinXOfT
  rw [hZ1, hZ2, kleinTheta_add_pi]
  dsimp only [w] at huniq
  linarith

/-! ## 5. Global integral curves on `T²` and `K` and exact orbit bijection -/

section ExactCount

variable (T2 K : RealAnalyticSurface)
variable (eT : T2.carrier ≃ₜ Torus2Carrier)
variable (heT : ∀ i, ∀ u ∈ T2.target i,
  eT (T2.invFun i u) = ((u 0 : AddCircle (2 * Real.pi)), (u 1 : AddCircle (2 * Real.pi))))
variable (eK : K.carrier ≃ₜ KleinBottleCarrier)
variable (heK : ∀ j, ∀ v ∈ K.target j,
  eK (K.invFun j v) =
    Quotient.mk kleinSetoid ((v 0 : AddCircle (2 * Real.pi)), (v 1 : AddCircle (2 * Real.pi))))

/-- Universal covering projection `ℝ × ℝ → T2.carrier`. -/
noncomputable def projT (p : ℝ × ℝ) : T2.carrier :=
  eT.symm ((p.1 : AddCircle (2 * Real.pi)), (p.2 : AddCircle (2 * Real.pi)))

/-- Universal covering projection `ℝ × ℝ → K.carrier`. -/
noncomputable def projK (p : ℝ × ℝ) : K.carrier :=
  eK.symm (Quotient.mk kleinSetoid ((p.1 : AddCircle (2 * Real.pi)), (p.2 : AddCircle (2 * Real.pi))))

lemma projT_continuous : Continuous (projT T2 eT) :=
  eT.symm.continuous.comp
    ((QuotientAddGroup.continuous_mk.comp continuous_fst).prodMk
      (QuotientAddGroup.continuous_mk.comp continuous_snd))

lemma projK_continuous : Continuous (projK K eK) :=
  eK.symm.continuous.comp
    (continuous_quot_mk.comp
      ((QuotientAddGroup.continuous_mk.comp continuous_fst).prodMk
        (QuotientAddGroup.continuous_mk.comp continuous_snd)))

lemma projT_eq_iff (p q : ℝ × ℝ) :
    projT T2 eT p = projT T2 eT q ↔
      ∃ k₁ k₂ : ℤ, p.1 = q.1 + (k₁ : ℝ) * (2 * Real.pi) ∧ p.2 = q.2 + (k₂ : ℝ) * (2 * Real.pi) := by
  unfold projT
  rw [eT.symm.injective.eq_iff, Prod.mk.injEq, modTwoPi_eq_iff_addCircle, modTwoPi_eq_iff_addCircle]
  tauto

lemma projK_eq_iff (p q : ℝ × ℝ) :
    projK K eK p = projK K eK q ↔
      (∃ k₁ k₂ : ℤ, p.1 = q.1 + (k₁ : ℝ) * (2 * Real.pi) ∧ p.2 = q.2 + (k₂ : ℝ) * (2 * Real.pi)) ∨
      (∃ k₁ k₂ : ℤ, p.1 = q.1 + Real.pi + (k₁ : ℝ) * (2 * Real.pi) ∧ p.2 = -q.2 + (k₂ : ℝ) * (2 * Real.pi)) := by
  unfold projK
  rw [eK.symm.injective.eq_iff, Quotient.eq]
  change (kleinSetoid.r _ _) ↔ _
  unfold kleinSetoid kleinInvolution
  simp only [Prod.mk.injEq]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · left
      obtain ⟨k₁, hk₁⟩ := (modTwoPi_eq_iff_addCircle _ _).mp h1
      obtain ⟨k₂, hk₂⟩ := (modTwoPi_eq_iff_addCircle _ _).mp h2
      exact ⟨k₁, k₂, hk₁, hk₂⟩
    · right
      have h1' : ((p.1 : AddCircle (2 * Real.pi))) = (((q.1 + Real.pi : ℝ) : AddCircle (2 * Real.pi))) := by
        simpa [QuotientAddGroup.mk_add] using h1
      have h2' : ((p.2 : AddCircle (2 * Real.pi))) = (((-q.2 : ℝ) : AddCircle (2 * Real.pi))) := by
        simpa [QuotientAddGroup.mk_neg] using h2
      obtain ⟨k₁, hk₁⟩ := (modTwoPi_eq_iff_addCircle _ _).mp h1'
      obtain ⟨k₂, hk₂⟩ := (modTwoPi_eq_iff_addCircle _ _).mp h2'
      exact ⟨k₁, k₂, hk₁, hk₂⟩
  · rintro (⟨k₁, k₂, hk₁, hk₂⟩ | ⟨k₁, k₂, hk₁, hk₂⟩)
    · left
      exact ⟨(modTwoPi_eq_iff_addCircle _ _).mpr ⟨k₁, hk₁⟩,
             (modTwoPi_eq_iff_addCircle _ _).mpr ⟨k₂, hk₂⟩⟩
    · right
      have h1' := (modTwoPi_eq_iff_addCircle _ _).mpr ⟨k₁, hk₁⟩
      have h2' := (modTwoPi_eq_iff_addCircle _ _).mpr ⟨k₂, hk₂⟩
      exact ⟨by simpa [QuotientAddGroup.mk_add] using h1',
             by simpa [QuotientAddGroup.mk_neg] using h2'⟩

/-- Derivative of `T2.toFun i (projT (γ₁ s, γ₂ s))` is `(γ₁' s, γ₂' s)`. -/
lemma hasDerivAt_T2_toFun_projT
    (heT' : ∀ i, ∀ u ∈ T2.target i,
      eT (T2.invFun i u) = ((u 0 : AddCircle (2 * Real.pi)), (u 1 : AddCircle (2 * Real.pi))))
    (i : T2.idx) {γ₁ γ₂ : ℝ → ℝ} {s₀ d₁ d₂ : ℝ}
    (hmem : projT T2 eT (γ₁ s₀, γ₂ s₀) ∈ T2.dom i)
    (hd1 : HasDerivAt γ₁ d₁ s₀) (hd2 : HasDerivAt γ₂ d₂ s₀) :
    HasDerivAt (fun s => T2.toFun i (projT T2 eT (γ₁ s, γ₂ s))) ![d₁, d₂] s₀ := by
  have hcont_γ : ContinuousAt (fun s => projT T2 eT (γ₁ s, γ₂ s)) s₀ :=
    (projT_continuous T2 eT).continuousAt.comp (hd1.continuousAt.prodMk hd2.continuousAt)
  have hcont_to : ContinuousAt (fun s => T2.toFun i (projT T2 eT (γ₁ s, γ₂ s))) s₀ :=
    ContinuousAt.comp (g := T2.toFun i) (f := fun s => projT T2 eT (γ₁ s, γ₂ s))
      ((T2.toFun_cont i).continuousAt ((T2.dom_open i).mem_nhds hmem)) hcont_γ
  have hmod : ∀ s, projT T2 eT (γ₁ s, γ₂ s) ∈ T2.dom i →
      ∃ k₁ k₂ : ℤ, T2.toFun i (projT T2 eT (γ₁ s, γ₂ s)) 0 - γ₁ s = (k₁ : ℝ) * (2 * Real.pi) ∧
        T2.toFun i (projT T2 eT (γ₁ s, γ₂ s)) 1 - γ₂ s = (k₂ : ℝ) * (2 * Real.pi) := by
    intro s hs
    have heq : projT T2 eT (T2.toFun i (projT T2 eT (γ₁ s, γ₂ s)) 0,
        T2.toFun i (projT T2 eT (γ₁ s, γ₂ s)) 1) = projT T2 eT (γ₁ s, γ₂ s) := by
      change eT.symm ((T2.toFun i (projT T2 eT (γ₁ s, γ₂ s)) 0 : AddCircle (2 * Real.pi)),
        (T2.toFun i (projT T2 eT (γ₁ s, γ₂ s)) 1 : AddCircle (2 * Real.pi))) = _
      rw [← heT' i _ (T2.mapsTo_toFun i hs), eT.symm_apply_apply, T2.left_inv i hs]
    obtain ⟨k₁, k₂, hk₁, hk₂⟩ := (projT_eq_iff T2 eT _ _).mp heq
    exact ⟨k₁, k₂, by linarith, by linarith⟩
  obtain ⟨k₁, k₂, hk₁, hk₂⟩ := hmod s₀ hmem
  have hc0 : ContinuousAt (fun s => T2.toFun i (projT T2 eT (γ₁ s, γ₂ s)) 0 - γ₁ s) s₀ :=
    ((continuous_apply 0).continuousAt.comp hcont_to).sub hd1.continuousAt
  have hc1 : ContinuousAt (fun s => T2.toFun i (projT T2 eT (γ₁ s, γ₂ s)) 1 - γ₂ s) s₀ :=
    ((continuous_apply 1).continuousAt.comp hcont_to).sub hd2.continuousAt
  have hev0 : ∀ᶠ s in 𝓝 s₀, |(T2.toFun i (projT T2 eT (γ₁ s, γ₂ s)) 0 - γ₁ s) - (k₁ : ℝ) * (2 * Real.pi)| < Real.pi := by
    have := Metric.tendsto_nhds.mp hc0.tendsto Real.pi Real.pi_pos
    filter_upwards [this] with s hs; rw [Real.dist_eq, hk₁] at hs; exact hs
  have hev1 : ∀ᶠ s in 𝓝 s₀, |(T2.toFun i (projT T2 eT (γ₁ s, γ₂ s)) 1 - γ₂ s) - (k₂ : ℝ) * (2 * Real.pi)| < Real.pi := by
    have := Metric.tendsto_nhds.mp hc1.tendsto Real.pi Real.pi_pos
    filter_upwards [this] with s hs; rw [Real.dist_eq, hk₂] at hs; exact hs
  have hev : (fun s => T2.toFun i (projT T2 eT (γ₁ s, γ₂ s))) =ᶠ[𝓝 s₀]
      fun s => ![γ₁ s + (k₁ : ℝ) * (2 * Real.pi), γ₂ s + (k₂ : ℝ) * (2 * Real.pi)] := by
    filter_upwards [hcont_γ.preimage_mem_nhds ((T2.dom_open i).mem_nhds hmem), hev0, hev1] with s hs h0 h1
    obtain ⟨m₁, m₂, hm₁, hm₂⟩ := hmod s hs
    rw [hm₁] at h0; rw [hm₂] at h1
    have hm1_eq : m₁ = k₁ := by
      have : (m₁ : ℝ) * (2 * Real.pi) - (k₁ : ℝ) * (2 * Real.pi) = ((m₁ - k₁ : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; ring
      rw [this, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h0
      exact int_eq_of_abs_sub_lt_one (by nlinarith [Real.pi_pos])
    have hm2_eq : m₂ = k₂ := by
      have : (m₂ : ℝ) * (2 * Real.pi) - (k₂ : ℝ) * (2 * Real.pi) = ((m₂ - k₂ : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; ring
      rw [this, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h1
      exact int_eq_of_abs_sub_lt_one (by nlinarith [Real.pi_pos])
    ext idx; fin_cases idx
    · simp [hm1_eq] at hm₁ ⊢; linarith
    · simp [hm2_eq] at hm₂ ⊢; linarith
  have hd_rhs : HasDerivAt (fun s => ![γ₁ s + (k₁ : ℝ) * (2 * Real.pi), γ₂ s + (k₂ : ℝ) * (2 * Real.pi)])
      ![d₁, d₂] s₀ :=
    hasDerivAt_fin2 (hd1.add_const ((k₁ : ℝ) * (2 * Real.pi))) (hd2.add_const ((k₂ : ℝ) * (2 * Real.pi)))
  exact hd_rhs.congr_of_eventuallyEq hev

/-- Derivative of `K.toFun j (projK (γ₁ s, γ₂ s))` is either `(d₁, d₂)` (in a `+`-chart) or
`(d₁, -d₂)` (in a `-`-chart), matching `kleinTdot_J_inv` / `kleinXdot_J_anti`. -/
lemma hasDerivAt_K_toFun_projK
    (heK' : ∀ j, ∀ v ∈ K.target j,
      eK (K.invFun j v) =
        Quotient.mk kleinSetoid ((v 0 : AddCircle (2 * Real.pi)), (v 1 : AddCircle (2 * Real.pi))))
    (j : K.idx) {γ₁ γ₂ : ℝ → ℝ} {s₀ d₁ d₂ : ℝ}
    (hmem : projK K eK (γ₁ s₀, γ₂ s₀) ∈ K.dom j)
    (hd1 : HasDerivAt γ₁ d₁ s₀) (hd2 : HasDerivAt γ₂ d₂ s₀) :
    (∃ k₁ k₂ : ℤ, K.toFun j (projK K eK (γ₁ s₀, γ₂ s₀)) =
        ![γ₁ s₀ + (k₁ : ℝ) * (2 * Real.pi), γ₂ s₀ + (k₂ : ℝ) * (2 * Real.pi)] ∧
      HasDerivAt (fun s => K.toFun j (projK K eK (γ₁ s, γ₂ s))) ![d₁, d₂] s₀) ∨
    (∃ k₁ k₂ : ℤ, K.toFun j (projK K eK (γ₁ s₀, γ₂ s₀)) =
        ![γ₁ s₀ + Real.pi + (k₁ : ℝ) * (2 * Real.pi), -γ₂ s₀ + (k₂ : ℝ) * (2 * Real.pi)] ∧
      HasDerivAt (fun s => K.toFun j (projK K eK (γ₁ s, γ₂ s))) ![d₁, -d₂] s₀) := by
  have hcont_γ : ContinuousAt (fun s => projK K eK (γ₁ s, γ₂ s)) s₀ :=
    (projK_continuous K eK).continuousAt.comp (hd1.continuousAt.prodMk hd2.continuousAt)
  have hcont_to : ContinuousAt (fun s => K.toFun j (projK K eK (γ₁ s, γ₂ s))) s₀ :=
    ContinuousAt.comp (g := K.toFun j) (f := fun s => projK K eK (γ₁ s, γ₂ s))
      ((K.toFun_cont j).continuousAt ((K.dom_open j).mem_nhds hmem)) hcont_γ
  have hmod : ∀ s, projK K eK (γ₁ s, γ₂ s) ∈ K.dom j →
      (∃ k₁ k₂ : ℤ, K.toFun j (projK K eK (γ₁ s, γ₂ s)) 0 - γ₁ s = (k₁ : ℝ) * (2 * Real.pi) ∧
        K.toFun j (projK K eK (γ₁ s, γ₂ s)) 1 - γ₂ s = (k₂ : ℝ) * (2 * Real.pi)) ∨
      (∃ k₁ k₂ : ℤ, K.toFun j (projK K eK (γ₁ s, γ₂ s)) 0 - γ₁ s = Real.pi + (k₁ : ℝ) * (2 * Real.pi) ∧
        K.toFun j (projK K eK (γ₁ s, γ₂ s)) 1 + γ₂ s = (k₂ : ℝ) * (2 * Real.pi)) := by
    intro s hs
    have heq : projK K eK (K.toFun j (projK K eK (γ₁ s, γ₂ s)) 0,
        K.toFun j (projK K eK (γ₁ s, γ₂ s)) 1) = projK K eK (γ₁ s, γ₂ s) := by
      change eK.symm (Quotient.mk kleinSetoid
        ((K.toFun j (projK K eK (γ₁ s, γ₂ s)) 0 : AddCircle (2 * Real.pi)),
         (K.toFun j (projK K eK (γ₁ s, γ₂ s)) 1 : AddCircle (2 * Real.pi)))) = _
      rw [← heK' j _ (K.mapsTo_toFun j hs), eK.symm_apply_apply, K.left_inv j hs]
    rcases (projK_eq_iff K eK _ _).mp heq with ⟨k₁, k₂, hk₁, hk₂⟩ | ⟨k₁, k₂, hk₁, hk₂⟩
    · left; exact ⟨k₁, k₂, by linarith, by linarith⟩
    · right; exact ⟨k₁, k₂, by linarith, by linarith⟩
  have hc0 : ContinuousAt (fun s => K.toFun j (projK K eK (γ₁ s, γ₂ s)) 0 - γ₁ s) s₀ :=
    ((continuous_apply 0).continuousAt.comp hcont_to).sub hd1.continuousAt
  rcases hmod s₀ hmem with ⟨k₁, k₂, hk₁, hk₂⟩ | ⟨k₁, k₂, hk₁, hk₂⟩
  · left
    have hc1 : ContinuousAt (fun s => K.toFun j (projK K eK (γ₁ s, γ₂ s)) 1 - γ₂ s) s₀ :=
      ((continuous_apply 1).continuousAt.comp hcont_to).sub hd2.continuousAt
    have hev0 : ∀ᶠ s in 𝓝 s₀, |(K.toFun j (projK K eK (γ₁ s, γ₂ s)) 0 - γ₁ s) - (k₁ : ℝ) * (2 * Real.pi)| < Real.pi / 2 := by
      have := Metric.tendsto_nhds.mp hc0.tendsto (Real.pi / 2) (by positivity)
      filter_upwards [this] with s hs; rw [Real.dist_eq, hk₁] at hs; exact hs
    have hev1 : ∀ᶠ s in 𝓝 s₀, |(K.toFun j (projK K eK (γ₁ s, γ₂ s)) 1 - γ₂ s) - (k₂ : ℝ) * (2 * Real.pi)| < Real.pi := by
      have := Metric.tendsto_nhds.mp hc1.tendsto Real.pi Real.pi_pos
      filter_upwards [this] with s hs; rw [Real.dist_eq, hk₂] at hs; exact hs
    have hev : (fun s => K.toFun j (projK K eK (γ₁ s, γ₂ s))) =ᶠ[𝓝 s₀]
        fun s => ![γ₁ s + (k₁ : ℝ) * (2 * Real.pi), γ₂ s + (k₂ : ℝ) * (2 * Real.pi)] := by
      filter_upwards [hcont_γ.preimage_mem_nhds ((K.dom_open j).mem_nhds hmem), hev0, hev1] with s hs h0 h1
      rcases hmod s hs with ⟨m₁, m₂, hm₁, hm₂⟩ | ⟨m₁, m₂, hm₁, _⟩
      · rw [hm₁] at h0; rw [hm₂] at h1
        have hm1_eq : m₁ = k₁ := by
          have : (m₁ : ℝ) * (2 * Real.pi) - (k₁ : ℝ) * (2 * Real.pi) = ((m₁ - k₁ : ℤ) : ℝ) * (2 * Real.pi) := by
            push_cast; ring
          rw [this, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h0
          exact int_eq_of_abs_sub_lt_one (by nlinarith [Real.pi_pos])
        have hm2_eq : m₂ = k₂ := by
          have : (m₂ : ℝ) * (2 * Real.pi) - (k₂ : ℝ) * (2 * Real.pi) = ((m₂ - k₂ : ℤ) : ℝ) * (2 * Real.pi) := by
            push_cast; ring
          rw [this, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h1
          exact int_eq_of_abs_sub_lt_one (by nlinarith [Real.pi_pos])
        ext idx; fin_cases idx
        · simp [hm1_eq] at hm₁ ⊢; linarith
        · simp [hm2_eq] at hm₂ ⊢; linarith
      · exfalso; rw [hm₁] at h0
        have : Real.pi + (m₁ : ℝ) * (2 * Real.pi) - (k₁ : ℝ) * (2 * Real.pi) =
            ((2 * (m₁ - k₁) + 1 : ℤ) : ℝ) * Real.pi := by push_cast; ring
        rw [this, abs_mul, abs_of_pos Real.pi_pos] at h0
        exact int_odd_abs_not_lt_one (m₁ - k₁) (by nlinarith [Real.pi_pos])
    refine ⟨k₁, k₂, hev.self_of_nhds, ?_⟩
    have hd_rhs : HasDerivAt (fun s => ![γ₁ s + (k₁ : ℝ) * (2 * Real.pi), γ₂ s + (k₂ : ℝ) * (2 * Real.pi)])
        ![d₁, d₂] s₀ :=
      hasDerivAt_fin2 (hd1.add_const ((k₁ : ℝ) * (2 * Real.pi))) (hd2.add_const ((k₂ : ℝ) * (2 * Real.pi)))
    exact hd_rhs.congr_of_eventuallyEq hev
  · right
    have hc1 : ContinuousAt (fun s => K.toFun j (projK K eK (γ₁ s, γ₂ s)) 1 + γ₂ s) s₀ :=
      ((continuous_apply 1).continuousAt.comp hcont_to).add hd2.continuousAt
    have hev0 : ∀ᶠ s in 𝓝 s₀, |(K.toFun j (projK K eK (γ₁ s, γ₂ s)) 0 - γ₁ s) - (Real.pi + (k₁ : ℝ) * (2 * Real.pi))| < Real.pi / 2 := by
      have := Metric.tendsto_nhds.mp hc0.tendsto (Real.pi / 2) (by positivity)
      filter_upwards [this] with s hs; rw [Real.dist_eq, hk₁] at hs; exact hs
    have hev1 : ∀ᶠ s in 𝓝 s₀, |(K.toFun j (projK K eK (γ₁ s, γ₂ s)) 1 + γ₂ s) - (k₂ : ℝ) * (2 * Real.pi)| < Real.pi := by
      have := Metric.tendsto_nhds.mp hc1.tendsto Real.pi Real.pi_pos
      filter_upwards [this] with s hs; rw [Real.dist_eq, hk₂] at hs; exact hs
    have hev : (fun s => K.toFun j (projK K eK (γ₁ s, γ₂ s))) =ᶠ[𝓝 s₀]
        fun s => ![γ₁ s + Real.pi + (k₁ : ℝ) * (2 * Real.pi), -γ₂ s + (k₂ : ℝ) * (2 * Real.pi)] := by
      filter_upwards [hcont_γ.preimage_mem_nhds ((K.dom_open j).mem_nhds hmem), hev0, hev1] with s hs h0 h1
      rcases hmod s hs with ⟨m₁, m₂, hm₁, _⟩ | ⟨m₁, m₂, hm₁, hm₂⟩
      · exfalso; rw [hm₁] at h0
        have : (m₁ : ℝ) * (2 * Real.pi) - (Real.pi + (k₁ : ℝ) * (2 * Real.pi)) =
            ((2 * (m₁ - k₁) - 1 : ℤ) : ℝ) * Real.pi := by push_cast; ring
        rw [this, abs_mul, abs_of_pos Real.pi_pos] at h0
        exact int_odd_sub_abs_not_lt_one (m₁ - k₁) (by nlinarith [Real.pi_pos])
      · rw [hm₁] at h0; rw [hm₂] at h1
        have hm1_eq : m₁ = k₁ := by
          have : Real.pi + (m₁ : ℝ) * (2 * Real.pi) - (Real.pi + (k₁ : ℝ) * (2 * Real.pi)) =
              ((m₁ - k₁ : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
          rw [this, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h0
          exact int_eq_of_abs_sub_lt_one (by nlinarith [Real.pi_pos])
        have hm2_eq : m₂ = k₂ := by
          have : (m₂ : ℝ) * (2 * Real.pi) - (k₂ : ℝ) * (2 * Real.pi) = ((m₂ - k₂ : ℤ) : ℝ) * (2 * Real.pi) := by
            push_cast; ring
          rw [this, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h1
          exact int_eq_of_abs_sub_lt_one (by nlinarith [Real.pi_pos])
        ext idx; fin_cases idx
        · simp [hm1_eq] at hm₁ ⊢; linarith
        · simp [hm2_eq] at hm₂ ⊢; linarith
    refine ⟨k₁, k₂, hev.self_of_nhds, ?_⟩
    have hd_rhs : HasDerivAt (fun s => ![γ₁ s + Real.pi + (k₁ : ℝ) * (2 * Real.pi), -γ₂ s + (k₂ : ℝ) * (2 * Real.pi)])
        ![d₁, -d₂] s₀ :=
      hasDerivAt_fin2 ((hd1.add_const Real.pi).add_const ((k₁ : ℝ) * (2 * Real.pi)))
        (hd2.neg.add_const ((k₂ : ℝ) * (2 * Real.pi)))
    exact hd_rhs.congr_of_eventuallyEq hev

/-- Time-shifting an integral curve yields an integral curve. -/
lemma isIntegralCurve_shift {S : RealAnalyticSurface} {X : AnalyticVectorField S}
    {γ : ℝ → S.carrier} (hγ : IsIntegralCurve X γ) (c : ℝ) :
    IsIntegralCurve X (fun s => γ (s + c)) := by
  refine ⟨hγ.1.comp (continuous_id.add continuous_const), fun t i hi => ?_⟩
  have hcomp := (hγ.2 (t + c) i hi).scomp t ((hasDerivAt_id' t).add_const c)
  simpa only [Function.comp_def, one_smul] using hcomp

set_option maxHeartbeats 400000 in
/-- Continuity of `s ↦ kleinSOfT c n₀ a Pequiv (z₀ + s) T0` for any `T0 ∈ [0, 2π]`. -/
lemma kleinSOfT_continuous_z0 {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (n₀ : ℕ)
    {a : ℝ} (ha : 0 < a) {M₁ : ℝ} (hM1 : 0 < M₁)
    (hH_lip : ∀ z₁ z₂ u, |kleinH c n₀ z₁ u - kleinH c n₀ z₂ u| ≤ M₁ * |z₁ - z₂|)
    (hcontr : 4 * Real.pi * M₁ * a < 1)
    (Pequiv : ℝ ≃ ℝ) (hPeq : ∀ z, Pequiv z = kleinP c n₀ a z)
    (z₀ : ℝ) {T0 : ℝ} (hT0 : T0 ∈ Icc (0 : ℝ) (2 * Real.pi)) :
    Continuous (fun s => kleinSOfT c n₀ a Pequiv (z₀ + s) T0) := by
  set ε : ℝ := ((kleinPrime n₀ + 1 : ℕ) : ℝ)⁻¹
  set N : ℝ := ((kleinPrime n₀ + 1 : ℕ) : ℝ)
  set ρ : ℝ := kleinRho n₀ a
  have hε_pos : 0 < ε := inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos _))
  let g : ℝ × ℝ → ℝ := fun p =>
    (kleinTdot c ε a p.2 (kleinSol c n₀ a (z₀ + p.1) p.2 + N * kleinTheta ρ p.2))⁻¹
  have hτ_eq : ∀ s, kleinSOfT c n₀ a Pequiv (z₀ + s) T0 = ∫ t in (0 : ℝ)..T0, g (s, t) := by
    intro s
    unfold kleinSOfT
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hT0.1] at ht
    unfold kleinXOfT
    have hZ := kleinZExt_eq_on_Icc hc0 hc1 n₀ ha hM1 hH_lip hcontr Pequiv hPeq (z₀ + s) 0
      (t := t) (by simpa using (⟨ht.1, le_trans ht.2 hT0.2⟩ : t ∈ Icc 0 (2 * Real.pi)))
    dsimp only [g]
    have hZ' : kleinZExt c n₀ a Pequiv (z₀ + s) t = kleinSol c n₀ a (z₀ + s) t := by
      simpa using hZ
    rw [hZ']
  have hsol_c : ContinuousOn (fun p : ℝ × ℝ => kleinSol c n₀ a (z₀ + p.1) p.2)
      (Set.univ ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
    (kleinSol_continuous_joint hc0 hc1 n₀ ha hM1 hH_lip hcontr).comp
      ((continuous_const.add continuous_fst).prodMk continuous_snd).continuousOn
      (fun p hp => ⟨mem_univ _, hp.2⟩)
  have hθ_c : Continuous (fun p : ℝ × ℝ => kleinTheta ρ p.2) :=
    (continuous_const.mul (Real.continuous_arctan.comp (Real.continuous_sin.div_const _))).comp continuous_snd
  have hx_c : ContinuousOn (fun p : ℝ × ℝ => kleinSol c n₀ a (z₀ + p.1) p.2 + N * kleinTheta ρ p.2)
      (Set.univ ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
    hsol_c.add (continuous_const.mul hθ_c).continuousOn
  have hf_joint : ContinuousOn g (Set.univ ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
    ((kleinTdot_continuous c ε a).continuousOn.comp
      (continuous_snd.continuousOn.prodMk hx_c) (fun _ _ => mem_univ _)).inv₀
      (fun _ _ => ne_of_gt (kleinTdot_pos hc0 hc1 hε_pos ha _ _))
  rw [continuous_iff_continuousAt]; intro s₀
  have hcomp_box : IsCompact (Icc (s₀ - 1) (s₀ + 1) ×ˢ Icc (0 : ℝ) T0) :=
    isCompact_Icc.prod isCompact_Icc
  have hunif := hcomp_box.uniformContinuousOn_of_continuous
    (hf_joint.mono (prod_mono (subset_univ _) (Icc_subset_Icc_right hT0.2)))
  rw [Metric.continuousAt_iff]; intro η hη
  obtain ⟨δu, hδu_pos, hδu⟩ := Metric.uniformContinuousOn_iff.mp hunif (η / (T0 + 1)) (div_pos hη (by linarith [hT0.1]))
  refine ⟨min 1 δu, lt_min zero_lt_one hδu_pos, fun s hs => ?_⟩
  rw [Real.dist_eq] at hs ⊢
  rw [hτ_eq s, hτ_eq s₀]
  have hcont_s : ContinuousOn (fun t => g (s, t)) (Icc 0 T0) :=
    hf_joint.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht => ⟨mem_univ _, ⟨ht.1, le_trans ht.2 hT0.2⟩⟩)
  have hcont_s0 : ContinuousOn (fun t => g (s₀, t)) (Icc 0 T0) :=
    hf_joint.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht => ⟨mem_univ _, ⟨ht.1, le_trans ht.2 hT0.2⟩⟩)
  rw [← intervalIntegral.integral_sub (hcont_s.intervalIntegrable_of_Icc hT0.1)
    (hcont_s0.intervalIntegrable_of_Icc hT0.1)]
  have hle : |∫ t in (0 : ℝ)..T0, (g (s, t) - g (s₀, t))| ≤ ∫ _ in (0 : ℝ)..T0, (η / (T0 + 1)) := by
    refine le_trans (intervalIntegral.abs_integral_le_integral_abs hT0.1)
      (intervalIntegral.integral_mono_on hT0.1
        ((hcont_s.sub hcont_s0).abs.intervalIntegrable_of_Icc hT0.1)
        intervalIntegrable_const fun t ht => ?_)
    have hs_box : (s, t) ∈ Icc (s₀ - 1) (s₀ + 1) ×ˢ Icc (0 : ℝ) T0 := by
      have h1 : |s - s₀| < 1 := lt_of_lt_of_le hs (min_le_left _ _)
      exact ⟨⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩, ht⟩
    have hs0_box : (s₀, t) ∈ Icc (s₀ - 1) (s₀ + 1) ×ˢ Icc (0 : ℝ) T0 :=
      ⟨⟨by linarith, by linarith⟩, ht⟩
    have hdist_p : dist (s, t) (s₀, t) < δu := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_left (abs_nonneg _)]
      exact lt_of_lt_of_le hs (min_le_right _ _)
    exact le_of_lt (by simpa [Real.dist_eq] using hδu (s, t) hs_box (s₀, t) hs0_box hdist_p)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
  have hlt : T0 * (η / (T0 + 1)) < η := by
    rw [mul_div_assoc', div_lt_iff₀ (by linarith [hT0.1] : 0 < T0 + 1)]
    nlinarith [hT0.1]
  linarith

/-- Helper: any two distinct periodic orbits of an analytic vector field are disjoint. -/
lemma periodicOrbits_disjoint {S : RealAnalyticSurface} {X : AnalyticVectorField S}
    {O₁ O₂ : Set S.carrier} (h1 : IsPeriodicOrbit X O₁) (h2 : IsPeriodicOrbit X O₂)
    (hne : O₁ ≠ O₂) : Disjoint O₁ O₂ := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  obtain ⟨γ₁, T₁, _, _, _, hγ1, rfl⟩ := h1
  obtain ⟨γ₂, T₂, _, _, _, hγ2, rfl⟩ := h2
  obtain ⟨t₁, rfl⟩ := hx1
  obtain ⟨t₂, ht₂⟩ := hx2
  apply hne
  have hshift : IsIntegralCurve X (fun s => γ₂ (s + (t₂ - t₁))) := isIntegralCurve_shift hγ2 (t₂ - t₁)
  have heq0 : γ₁ t₁ = γ₂ (t₁ + (t₂ - t₁)) := by rw [add_sub_cancel]; exact ht₂.symm
  have hfun := integralCurve_unique hγ1 hshift heq0
  ext y
  simp only [mem_range]
  constructor
  · rintro ⟨s, rfl⟩; exact ⟨s + (t₂ - t₁), (congrFun hfun s).symm⟩
  · rintro ⟨s, rfl⟩
    refine ⟨s - (t₂ - t₁), ?_⟩
    have := congrFun hfun (s - (t₂ - t₁))
    simpa [sub_add_cancel] using this

/-- Helper: if a vector field has finitely many periodic orbits in total, then every periodic
orbit is isolated (`IsIsolatedPeriodicOrbit`). -/
lemma isIsolatedPeriodicOrbit_of_finite_all {S : RealAnalyticSurface} {X : AnalyticVectorField S}
    (hfin : {O : Set S.carrier | IsPeriodicOrbit X O}.Finite)
    {O : Set S.carrier} (hO : IsPeriodicOrbit X O) :
    IsIsolatedPeriodicOrbit X O := by
  refine ⟨hO, ?_⟩
  let others : Set (Set S.carrier) := {O' | IsPeriodicOrbit X O' ∧ O' ≠ O}
  have hothers_fin : others.Finite := hfin.subset (fun _ h => h.1)
  have hclosed_each : ∀ O' ∈ others, IsClosed O' := by
    rintro O' ⟨⟨γ, T, hT, hper, _, hγ, rfl⟩, _⟩
    have hrange : Set.range γ = γ '' Icc 0 T := by
      ext y; constructor
      · rintro ⟨t, rfl⟩
        have hfl : t - (⌊t / T⌋ : ℝ) * T ∈ Icc 0 T := by
          constructor
          · have := (le_div_iff₀ hT).mp (Int.floor_le (t / T)); linarith
          · have := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T)); linarith
        refine ⟨t - (⌊t / T⌋ : ℝ) * T, hfl, ?_⟩
        have hper_int : ∀ k : ℤ, ∀ s, γ (s + (k : ℝ) * T) = γ s := by
          intro k
          induction k using Int.induction_on with
          | zero => intro s; simp
          | succ n ih =>
            intro s
            have : s + (((n : ℤ) + 1 : ℤ) : ℝ) * T = (s + ((n : ℤ) : ℝ) * T) + T := by push_cast; ring
            rw [this, hper, ih]
          | pred n ih =>
            intro s
            have h1 := hper (s + ((-(n : ℤ) - 1 : ℤ) : ℝ) * T)
            have h2 : s + ((-(n : ℤ) - 1 : ℤ) : ℝ) * T + T = s + ((-(n : ℤ) : ℤ) : ℝ) * T := by
              push_cast; ring
            rw [h2, ih] at h1; exact h1.symm
        have := hper_int (-⌊t / T⌋) t
        simpa [sub_eq_add_neg] using this
      · rintro ⟨t, _, rfl⟩; exact ⟨t, rfl⟩
    rw [hrange]
    exact (isCompact_Icc.image hγ.1).isClosed
  refine ⟨(⋃₀ others)ᶜ, (hothers_fin.isClosed_sUnion hclosed_each).isOpen_compl, ?_, ?_⟩
  · intro x hx
    simp only [mem_compl_iff, mem_sUnion, not_exists, not_and]
    intro O' hO' hx'
    exact Set.disjoint_left.mp (periodicOrbits_disjoint hO hO'.1 hO'.2.symm) hx hx'
  · intro O' hO' hsub
    by_contra hne
    have ⟨γ', _, _, _, _, _, hO'eq⟩ := hO'
    have hmem : γ' 0 ∈ (⋃₀ others)ᶜ := hsub (hO'eq ▸ ⟨0, rfl⟩)
    exact hmem ⟨O', ⟨hO', hne⟩, hO'eq ▸ ⟨0, rfl⟩⟩

set_option maxHeartbeats 600000 in
/-- Main unified engine: for `n ≥ 1`, produces the parameter `p : T2.carrier` where
`kleinTorusFamily` has exact `2n` hyperbolic periodic orbits and `kleinBottleFamily` has
exact `n + 1` periodic orbits, all hyperbolic, of which exact `n - 1` separate `K`. -/
theorem klein_exact_realization_both (n : ℕ) (hn : 1 ≤ n) :
    ∃ p : T2.carrier,
      let XT := (kleinTorusFamily T2 heT).eval p
      let XK := (kleinBottleFamily T2 K heT heK).eval p
      IsNonsingular XT ∧
      {O : Set T2.carrier | IsPeriodicOrbit XT O}.encard = (2 * n : ℕ∞) ∧
      (∀ O, IsPeriodicOrbit XT O → IsHyperbolicPeriodicOrbit XT O) ∧
      IsNonsingular XK ∧
      {O : Set K.carrier | IsPeriodicOrbit XK O}.encard = (n + 1 : ℕ∞) ∧
      (∀ O, IsPeriodicOrbit XK O → IsHyperbolicPeriodicOrbit XK O) ∧
      {O : Set K.carrier | IsSeparatingPeriodicOrbit XK O}.encard = (n - 1 : ℕ∞) := by
  set n₀ : ℕ := n - 1
  have hn_eq : n₀ + 1 = n := Nat.sub_add_cancel hn
  have hc0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hc1 : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨_, M₁, _, _, hM1, _, _, _, hH_lip, _⟩ := kleinH_uniform_bounds hc0 hc1 n₀
  obtain ⟨a₀, ha0_pos, ha0⟩ := kleinP_exact_hyperbolic_fixed_points hc0 hc1 n₀
  obtain ⟨a₁, ha1_pos, ha1⟩ := klein_return_maps_analytic hc0 hc1 n₀
  set a : ℝ := min (min (1 / 2) (1 / (8 * Real.pi * M₁))) (min (a₀ / 2) (a₁ / 2))
  have ha_pos : 0 < a := lt_min (lt_min (by norm_num) (by positivity)) (lt_min (by positivity) (by positivity))
  have ha_lt1 : a < 1 := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (by norm_num)
  have ha_lt_a0 : a < a₀ := lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (by linarith)
  have ha_lt_a1 : a < a₁ := lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (by linarith)
  have hcontr : 4 * Real.pi * M₁ * a < 1 := by
    have h1 : a ≤ 1 / (8 * Real.pi * M₁) := le_trans (min_le_left _ _) (min_le_right _ _)
    have h2 : 8 * Real.pi * M₁ * a ≤ 1 := by
      have := (le_div_iff₀ (by positivity : 0 < 8 * Real.pi * M₁)).mp h1
      linarith
    linarith [mul_pos (by positivity : 0 < 4 * Real.pi * M₁) ha_pos]
  obtain ⟨hP_diff, hP_mono, hP_per, hP_dev, hR_anti, hR_per, hRR, hcard_P, hhyp_P⟩ :=
    ha0 a ha_pos ha_lt_a0
  obtain ⟨hQ_an, hR_an, hP_an⟩ := ha1 a ha_pos ha_lt_a1
  set ε : ℝ := ((kleinPrime n₀ + 1 : ℕ) : ℝ)⁻¹
  have hε_pos : 0 < ε := inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos _))
  have hε_lt1 : ε < 1 := by
    dsimp only [ε]
    rw [inv_lt_one_iff₀]; right
    have h2 : 2 ≤ kleinPrime n₀ + 1 := Nat.succ_le_succ (Nat.Prime.one_lt (kleinPrime_prime n₀)).le
    exact_mod_cast (show 1 < kleinPrime n₀ + 1 by omega)
  -- Pick parameter `p ∈ T2.carrier` with `(sin u₀, sin u₁) = (ε, a)`:
  set p : T2.carrier := projT T2 eT (Real.arcsin ε, Real.arcsin a)
  have hp_sin : ∀ α : T2.idx, p ∈ T2.dom α →
      Real.sin (T2.toFun α p 0) = ε ∧ Real.sin (T2.toFun α p 1) = a := by
    intro α hα
    have heq : projT T2 eT (T2.toFun α p 0, T2.toFun α p 1) = projT T2 eT (Real.arcsin ε, Real.arcsin a) := by
      change eT.symm ((T2.toFun α p 0 : AddCircle (2 * Real.pi)), (T2.toFun α p 1 : AddCircle (2 * Real.pi))) = p
      rw [← heT α _ (T2.mapsTo_toFun α hα), eT.symm_apply_apply, T2.left_inv α hα]
    obtain ⟨k₁, k₂, hk₁, hk₂⟩ := (projT_eq_iff T2 eT _ _).mp heq
    dsimp only at hk₁ hk₂
    rw [hk₁, hk₂, sin_add_int_two_pi, sin_add_int_two_pi,
      Real.sin_arcsin (by linarith) (le_of_lt hε_lt1),
      Real.sin_arcsin (by linarith) (le_of_lt ha_lt1)]
    exact ⟨rfl, rfl⟩
  -- Explicit formula for `XT.localVec` and `XK.localVec`:
  let XT := (kleinTorusFamily T2 heT).eval p
  let XK := (kleinBottleFamily T2 K heT heK).eval p
  have hXT_local : ∀ i x, XT.localVec i x = ![kleinTdot (1 / 2) ε a (x 0) (x 1),
      kleinXdot (1 / 2) ε a (x 0) (x 1)] := by
    intro i x
    dsimp only [XT, AnalyticVectorFieldFamily.eval, kleinTorusFamily]
    have hspec := Classical.choose_spec (show ∃ α : T2.idx, p ∈ T2.dom α from
      Set.mem_iUnion.mp (by rw [T2.cover]; exact Set.mem_univ p))
    obtain ⟨hs0, hs1⟩ := hp_sin _ hspec
    rw [hs0, hs1]
  have hXK_local : ∀ j x, XK.localVec j x = ![kleinTdot (1 / 2) ε a (x 0) (x 1),
      kleinXdot (1 / 2) ε a (x 0) (x 1)] := by
    intro j x
    dsimp only [XK, AnalyticVectorFieldFamily.eval, kleinBottleFamily]
    have hspec := Classical.choose_spec (show ∃ α : T2.idx, p ∈ T2.dom α from
      Set.mem_iUnion.mp (by rw [T2.cover]; exact Set.mem_univ p))
    obtain ⟨hs0, hs1⟩ := hp_sin _ hspec
    rw [hs0, hs1]
  -- Nonsingularity of `XT` and `XK`:
  have hXT_ns : IsNonsingular XT := by
    intro i x _ h0
    have h1 := congrFun h0 0
    rw [hXT_local] at h1
    exact ne_of_gt (kleinTdot_pos hc0 hc1 hε_pos ha_pos (x 0) (x 1)) h1
  have hXK_ns : IsNonsingular XK := by
    intro j x _ h0
    have h1 := congrFun h0 0
    rw [hXK_local] at h1
    exact ne_of_gt (kleinTdot_pos hc0 hc1 hε_pos ha_pos (x 0) (x 1)) h1
  -- Global flow objects:
  let Pequiv : ℝ ≃ ℝ := circleLiftEquiv hP_diff.continuous hP_mono hP_per
  have hPeq : ∀ z, Pequiv z = kleinP (1 / 2) n₀ a z := fun _ => rfl
  let xOfT : ℝ → ℝ → ℝ := kleinXOfT (1 / 2) n₀ a Pequiv
  let sOfT : ℝ → ℝ → ℝ := kleinSOfT (1 / 2) n₀ a Pequiv
  have hsOfT_bij : ∀ z₀, (∀ t, HasDerivAt (sOfT z₀) (kleinTdot (1 / 2) ε a t (xOfT z₀ t))⁻¹ t) ∧
      StrictMono (sOfT z₀) ∧ Function.Bijective (sOfT z₀) :=
    fun z₀ => kleinSOfT_bijective hc0 hc1 n₀ ha_pos hM1 hH_lip hcontr Pequiv hPeq z₀
  let tOfS : ℝ → ℝ → ℝ := fun z₀ => (Equiv.ofBijective (sOfT z₀) (hsOfT_bij z₀).2.2).symm
  have htOfS_left : ∀ z₀ t, tOfS z₀ (sOfT z₀ t) = t := fun z₀ t =>
    (Equiv.ofBijective (sOfT z₀) (hsOfT_bij z₀).2.2).symm_apply_apply t
  have htOfS_right : ∀ z₀ s, sOfT z₀ (tOfS z₀ s) = s := fun z₀ s =>
    (Equiv.ofBijective (sOfT z₀) (hsOfT_bij z₀).2.2).apply_symm_apply s
  have htOfS_zero : ∀ z₀, tOfS z₀ 0 = 0 := fun z₀ => by
    have hs0 : sOfT z₀ 0 = 0 := by unfold sOfT kleinSOfT; exact intervalIntegral.integral_same
    exact (hsOfT_bij z₀).2.2.1 (by rw [htOfS_right, hs0])
  have htOfS_mono : ∀ z₀, StrictMono (tOfS z₀) := fun z₀ s₁ s₂ hlt => by
    by_contra hnot; push Not at hnot
    have := (hsOfT_bij z₀).2.1.monotone hnot
    rw [htOfS_right, htOfS_right] at this; linarith
  have htOfS_cont : ∀ z₀, Continuous (tOfS z₀) := fun z₀ => by
    rw [continuous_iff_continuousAt]; intro s
    have hlt : ∀ ε' > 0, ∃ δ > 0, ∀ s', |s' - s| < δ → |tOfS z₀ s' - tOfS z₀ s| < ε' := by
      intro ε' hε'
      set t := tOfS z₀ s
      have hlo : sOfT z₀ (t - ε') < s := by
        rw [← htOfS_right z₀ s]; exact (hsOfT_bij z₀).2.1 (by linarith)
      have hhi : s < sOfT z₀ (t + ε') := by
        rw [← htOfS_right z₀ s]; exact (hsOfT_bij z₀).2.1 (by linarith)
      refine ⟨min (s - sOfT z₀ (t - ε')) (sOfT z₀ (t + ε') - s), lt_min (by linarith) (by linarith), fun s' hs' => ?_⟩
      rw [abs_lt] at hs' ⊢
      have h1 : sOfT z₀ (t - ε') < s' := by linarith [min_le_left (s - sOfT z₀ (t - ε')) (sOfT z₀ (t + ε') - s)]
      have h2 : s' < sOfT z₀ (t + ε') := by linarith [min_le_right (s - sOfT z₀ (t - ε')) (sOfT z₀ (t + ε') - s)]
      have h3 := htOfS_mono z₀ h1; rw [htOfS_left] at h3
      have h4 := htOfS_mono z₀ h2; rw [htOfS_left] at h4
      exact ⟨by linarith, by linarith⟩
    rw [Metric.continuousAt_iff]
    intro ε' hε'
    simpa [Real.dist_eq] using hlt ε' hε'
  have htOfS_deriv : ∀ z₀ s, HasDerivAt (tOfS z₀)
      (kleinTdot (1 / 2) ε a (tOfS z₀ s) (xOfT z₀ (tOfS z₀ s))) s := by
    intro z₀ s
    have hinv_ne : (kleinTdot (1 / 2) ε a (tOfS z₀ s) (xOfT z₀ (tOfS z₀ s)))⁻¹ ≠ 0 :=
      inv_ne_zero (ne_of_gt (kleinTdot_pos hc0 hc1 hε_pos ha_pos _ _))
    have hd := HasDerivAt.of_local_left_inverse (htOfS_cont z₀).continuousAt
      ((hsOfT_bij z₀).1 (tOfS z₀ s)) hinv_ne
      (Filter.Eventually.of_forall (htOfS_right z₀))
    simpa [inv_inv] using hd
  have hxOfS_deriv : ∀ z₀ s, HasDerivAt (fun u => xOfT z₀ (tOfS z₀ u))
      (kleinXdot (1 / 2) ε a (tOfS z₀ s) (xOfT z₀ (tOfS z₀ s))) s := by
    intro z₀ s
    have hd1 := kleinXOfT_hasDerivAt hc0 hc1 n₀ ha_pos hM1 hH_lip hcontr Pequiv hPeq z₀ (tOfS z₀ s)
    have hd2 := htOfS_deriv z₀ s
    have hcomp := hd1.comp s hd2
    have hne : kleinTdot (1 / 2) ε a (tOfS z₀ s) (xOfT z₀ (tOfS z₀ s)) ≠ 0 :=
      ne_of_gt (kleinTdot_pos hc0 hc1 hε_pos ha_pos _ _)
    rw [div_mul_cancel₀ _ hne] at hcomp
    exact hcomp
  -- Global integral curves on `T2` and `K`:
  let γT : ℝ → ℝ → T2.carrier := fun z₀ s => projT T2 eT (tOfS z₀ s, xOfT z₀ (tOfS z₀ s))
  let γK : ℝ → ℝ → K.carrier := fun z₀ s => projK K eK (tOfS z₀ s, xOfT z₀ (tOfS z₀ s))
  have hγT_ic : ∀ z₀, IsIntegralCurve XT (γT z₀) := by
    intro z₀
    refine ⟨(projT_continuous T2 eT).comp ((htOfS_cont z₀).prodMk
      ((continuous_iff_continuousAt.mpr fun t =>
        (kleinXOfT_hasDerivAt hc0 hc1 n₀ ha_pos hM1 hH_lip hcontr Pequiv hPeq z₀ t).continuousAt).comp
        (htOfS_cont z₀))), fun s i hi => ?_⟩
    have hd := hasDerivAt_T2_toFun_projT T2 eT heT i hi (htOfS_deriv z₀ s) (hxOfS_deriv z₀ s)
    rw [hXT_local]
    have heq : projT T2 eT (T2.toFun i (γT z₀ s) 0, T2.toFun i (γT z₀ s) 1) =
        projT T2 eT (tOfS z₀ s, xOfT z₀ (tOfS z₀ s)) := by
      change eT.symm ((T2.toFun i (γT z₀ s) 0 : AddCircle (2 * Real.pi)),
        (T2.toFun i (γT z₀ s) 1 : AddCircle (2 * Real.pi))) = γT z₀ s
      rw [← heT i _ (T2.mapsTo_toFun i hi), eT.symm_apply_apply, T2.left_inv i hi]
    obtain ⟨k₁, k₂, hk₁, hk₂⟩ := (projT_eq_iff T2 eT _ _).mp heq
    dsimp only at hk₁ hk₂
    rw [hk₁, hk₂, kleinTdot_add_int, kleinXdot_add_int]
    exact hd
  have hγK_ic : ∀ z₀, IsIntegralCurve XK (γK z₀) := by
    intro z₀
    refine ⟨(projK_continuous K eK).comp ((htOfS_cont z₀).prodMk
      ((continuous_iff_continuousAt.mpr fun t =>
        (kleinXOfT_hasDerivAt hc0 hc1 n₀ ha_pos hM1 hH_lip hcontr Pequiv hPeq z₀ t).continuousAt).comp
        (htOfS_cont z₀))), fun s j hj => ?_⟩
    rw [hXK_local]
    rcases hasDerivAt_K_toFun_projK K eK heK j hj (htOfS_deriv z₀ s) (hxOfS_deriv z₀ s) with
      ⟨k₁, k₂, hcoord, hd⟩ | ⟨k₁, k₂, hcoord, hd⟩
    · rw [hcoord]
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, kleinTdot_add_int, kleinXdot_add_int] using hd
    · rw [hcoord]
      have h1 : kleinTdot (1 / 2) ε a (tOfS z₀ s + Real.pi + (k₁ : ℝ) * (2 * Real.pi))
          (-xOfT z₀ (tOfS z₀ s) + (k₂ : ℝ) * (2 * Real.pi)) =
          kleinTdot (1 / 2) ε a (tOfS z₀ s) (xOfT z₀ (tOfS z₀ s)) := by
        rw [kleinTdot_add_int, kleinTdot_J_inv]
      have h2 : kleinXdot (1 / 2) ε a (tOfS z₀ s + Real.pi + (k₁ : ℝ) * (2 * Real.pi))
          (-xOfT z₀ (tOfS z₀ s) + (k₂ : ℝ) * (2 * Real.pi)) =
          -kleinXdot (1 / 2) ε a (tOfS z₀ s) (xOfT z₀ (tOfS z₀ s)) := by
        rw [kleinXdot_add_int, kleinXdot_J_anti]
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, h1, h2] using hd
  -- `z₀ ↦ xOfT z₀ t` is a strictly increasing `2π`-equivariant bijection `ℝ ≃ ℝ` for every `t`:
  have hxOfT_add_two_pi : ∀ z₀ t, xOfT (z₀ + 2 * Real.pi) t = xOfT z₀ t + 2 * Real.pi := by
    intro z₀ t
    unfold xOfT kleinXOfT
    rw [kleinZExt_add_two_pi hc0 hc1 n₀ ha_pos hM1 hH_lip hcontr Pequiv hPeq hP_per]; ring
  have hxOfT_mono : ∀ t, StrictMono (fun z₀ => xOfT z₀ t) := fun t z₁ z₂ hlt => by
    unfold xOfT kleinXOfT
    linarith [kleinZExt_strictMono_z0 hc0 hc1 n₀ ha_pos hM1 hH_lip hcontr Pequiv hPeq hP_mono t hlt]
  have hxOfT_cont_z0 : ∀ t, Continuous (fun z₀ => xOfT z₀ t) := fun t => by
    unfold xOfT kleinXOfT kleinZExt
    have hPequiv_cont : ∀ k : ℤ, Continuous (Pequiv ^ k) := by
      intro k
      induction k using Int.induction_on with
      | zero => simpa using continuous_id
      | succ m ih =>
        have hpow : (fun w => (Pequiv ^ ((m : ℤ) + 1)) w) = fun w => Pequiv ((Pequiv ^ (m : ℤ)) w) := by
          funext w
          have h1 : (m : ℤ) + 1 = 1 + (m : ℤ) := by ring
          rw [h1, zpow_add, zpow_one]; rfl
        have hcont_c : Continuous (fun w => (Pequiv ^ ((m : ℤ) + 1)) w) := by
          rw [hpow]; exact hP_diff.continuous.comp ih
        exact hcont_c
      | pred m ih =>
        -- Inverse of `Pequiv` is continuous (strict mono bijection on ℝ):
        have hPinv_cont : Continuous Pequiv.symm := by
          rw [continuous_iff_continuousAt]; intro y
          rw [Metric.continuousAt_iff]; intro ε' hε'
          set x := Pequiv.symm y
          have hlo : Pequiv (x - ε') < y := by
            conv_rhs => rw [← Pequiv.apply_symm_apply y]
            exact hP_mono (by linarith)
          have hhi : y < Pequiv (x + ε') := by
            conv_lhs => rw [← Pequiv.apply_symm_apply y]
            exact hP_mono (by linarith)
          refine ⟨min (y - Pequiv (x - ε')) (Pequiv (x + ε') - y), lt_min (by linarith) (by linarith), fun y' hy' => ?_⟩
          rw [Real.dist_eq, abs_lt] at hy' ⊢
          have h1 : Pequiv (x - ε') < y' := by linarith [min_le_left (y - Pequiv (x - ε')) (Pequiv (x + ε') - y)]
          have h2 : y' < Pequiv (x + ε') := by linarith [min_le_right (y - Pequiv (x - ε')) (Pequiv (x + ε') - y)]
          have h3 : x - ε' < Pequiv.symm y' := by
            by_contra hn'; push Not at hn'
            have := hP_mono.monotone hn'; rw [← hPeq, ← hPeq, Pequiv.apply_symm_apply] at this; linarith
          have h4 : Pequiv.symm y' < x + ε' := by
            by_contra hn'; push Not at hn'
            have := hP_mono.monotone hn'; rw [← hPeq, ← hPeq, Pequiv.apply_symm_apply] at this; linarith
          exact ⟨by linarith, by linarith⟩
        have hpow : (fun w => (Pequiv ^ (-(m : ℤ) - 1)) w) = fun w => Pequiv.symm ((Pequiv ^ (-(m : ℤ))) w) := by
          funext w
          have h1 : -(m : ℤ) - 1 = (-1 : ℤ) + -(m : ℤ) := by ring
          rw [h1, zpow_add, zpow_neg_one]; rfl
        have hcont_c : Continuous (fun w => (Pequiv ^ (-(m : ℤ) - 1)) w) := by
          rw [hpow]; exact hPinv_cont.comp ih
        exact hcont_c
    have hsol_c : Continuous (fun z => kleinSol (1 / 2) n₀ a z (modTwoPi t)) := by
      have hmem := modTwoPi_mem t
      have hj := kleinSol_continuous_joint hc0 hc1 n₀ ha_pos hM1 hH_lip hcontr
      have hcomp : ContinuousOn (fun z => kleinSol (1 / 2) n₀ a z (modTwoPi t)) Set.univ :=
        hj.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun w _ => ⟨mem_univ _, ⟨hmem.1, le_of_lt hmem.2⟩⟩)
      exact continuousOn_univ.mp hcomp
    exact (hsol_c.comp (hPequiv_cont _)).add continuous_const
  have hxOfT_surj : ∀ t, Function.Surjective (fun z₀ => xOfT z₀ t) := fun t =>
    (circleLiftEquiv (hxOfT_cont_z0 t) (hxOfT_mono t) (fun z => hxOfT_add_two_pi z t)).surjective
  -- Every point of `T2` lies on some `γT z₀`, and every point of `K` lies on some `γK z₀`:
  have hcover_T : ∀ q : T2.carrier, ∃ z₀ s₀ : ℝ, γT z₀ s₀ = q := by
    intro q
    obtain ⟨t₀, ht₀⟩ := QuotientAddGroup.mk_surjective (eT q).1
    obtain ⟨x₀, hx₀⟩ := QuotientAddGroup.mk_surjective (eT q).2
    obtain ⟨z₀, hz₀⟩ := hxOfT_surj t₀ x₀
    dsimp only at hz₀
    refine ⟨z₀, sOfT z₀ t₀, ?_⟩
    dsimp only [γT]
    rw [htOfS_left, hz₀]
    change eT.symm ((t₀ : AddCircle (2 * Real.pi)), (x₀ : AddCircle (2 * Real.pi))) = q
    rw [ht₀, hx₀, Prod.mk.eta, eT.symm_apply_apply]
  have hcover_K : ∀ q : K.carrier, ∃ z₀ s₀ : ℝ, γK z₀ s₀ = q := by
    intro q
    obtain ⟨pT, hpT⟩ := Quotient.exists_rep (eK q)
    obtain ⟨t₀, ht₀⟩ := QuotientAddGroup.mk_surjective pT.1
    obtain ⟨x₀, hx₀⟩ := QuotientAddGroup.mk_surjective pT.2
    obtain ⟨z₀, hz₀⟩ := hxOfT_surj t₀ x₀
    dsimp only at hz₀
    refine ⟨z₀, sOfT z₀ t₀, ?_⟩
    dsimp only [γK]
    rw [htOfS_left, hz₀]
    change eK.symm (Quotient.mk kleinSetoid ((t₀ : AddCircle (2 * Real.pi)), (x₀ : AddCircle (2 * Real.pi)))) = q
    rw [ht₀, hx₀, Prod.mk.eta, hpT, eK.symm_apply_apply]
  -- Useful evaluations of `xOfT` at multiples of `2π` and `π`:
  have hxOfT_zero : ∀ z₀, xOfT z₀ 0 = z₀ := fun z₀ => by
    unfold xOfT kleinXOfT kleinZExt modTwoPi
    have h1 := kleinSol_spec hc0 hc1 n₀ ha_pos hM1 hH_lip hcontr z₀
    simp only [zero_div, Int.floor_zero, Int.cast_zero, zero_mul, sub_zero, zpow_zero,
      Equiv.Perm.coe_one, id_eq, kleinTheta_zero, mul_zero, add_zero]
    exact h1.2.1
  have hxOfT_two_pi_mul : ∀ z₀ (k : ℤ), xOfT z₀ ((k : ℝ) * (2 * Real.pi)) = (Pequiv ^ k) z₀ := by
    intro z₀ k
    unfold xOfT kleinXOfT
    have hθ : kleinTheta (kleinRho n₀ a) ((k : ℝ) * (2 * Real.pi)) = 0 := by
      have := kleinTheta_add_int_two_pi (kleinRho n₀ a) 0 k
      simpa [kleinTheta_zero] using this
    have hZ := kleinZExt_eq_on_Icc hc0 hc1 n₀ ha_pos hM1 hH_lip hcontr Pequiv hPeq z₀ k
      (t := (k : ℝ) * (2 * Real.pi)) ⟨le_rfl, by push_cast; linarith [Real.pi_pos]⟩
    have h1 := kleinSol_spec hc0 hc1 n₀ ha_pos hM1 hH_lip hcontr ((Pequiv ^ k) z₀)
    rw [hZ, sub_self, h1.2.1, hθ, mul_zero, add_zero]
  have hxOfT_pi_add : ∀ z₀ (k : ℤ),
      xOfT z₀ (Real.pi + (k : ℝ) * (2 * Real.pi)) = -kleinR (1 / 2) n₀ a ((Pequiv ^ k) z₀) := by
    intro z₀ k
    unfold xOfT kleinXOfT
    have hθ : kleinTheta (kleinRho n₀ a) (Real.pi + (k : ℝ) * (2 * Real.pi)) = 0 := by
      rw [kleinTheta_add_int_two_pi, kleinTheta_pi]
    have hZ := kleinZExt_eq_on_Icc hc0 hc1 n₀ ha_pos hM1 hH_lip hcontr Pequiv hPeq z₀ k
      (t := Real.pi + (k : ℝ) * (2 * Real.pi))
      ⟨by linarith [Real.pi_pos], by push_cast; linarith [Real.pi_pos]⟩
    have hsub : Real.pi + (k : ℝ) * (2 * Real.pi) - (k : ℝ) * (2 * Real.pi) = Real.pi := by ring
    rw [hZ, hsub, hθ, mul_zero, add_zero]
    unfold kleinR kleinQ; ring
  have hPequiv_nat : ∀ (m : ℕ) z, (Pequiv ^ (m : ℤ)) z = (kleinP (1 / 2) n₀ a)^[m] z := by
    intro m
    induction m with
    | zero => intro z; simp
    | succ m ih =>
      intro z
      have : (Pequiv ^ ((m + 1 : ℕ) : ℤ)) z = Pequiv ((Pequiv ^ (m : ℤ)) z) := by
        rw [Nat.cast_succ, add_comm, zpow_add, zpow_one]; rfl
      rw [this, ih, hPeq, Function.iterate_succ_apply']
  -- At least one fixed point of `P` exists (since `encard = 2n ≥ 2`):
  have hFixP_nonempty : {z ∈ Ico (0 : ℝ) (2 * Real.pi) | kleinP (1 / 2) n₀ a z = z}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Set.encard_empty] at hcard_P
    have hne : (0 : ℕ∞) ≠ (2 * (n₀ + 1) : ℕ∞) := by
      have : 0 < 2 * (n₀ + 1) := by omega
      exact_mod_cast (ne_of_lt this)
    exact hne hcard_P
  obtain ⟨z_star, _, hz_star⟩ := hFixP_nonempty
  -- Helper: `P` commutes with `R` and with `Pequiv ^ k`:
  have hR_P_comm : ∀ z, kleinR (1 / 2) n₀ a (kleinP (1 / 2) n₀ a z) =
      kleinP (1 / 2) n₀ a (kleinR (1 / 2) n₀ a z) := fun z => by
    rw [← hRR z, hRR]
  have hR_Piter_comm : ∀ (m : ℕ) z,
      kleinR (1 / 2) n₀ a ((kleinP (1 / 2) n₀ a)^[m] z) =
        (kleinP (1 / 2) n₀ a)^[m] (kleinR (1 / 2) n₀ a z) := by
    intro m
    induction m with
    | zero => intro z; simp
    | succ m ih =>
      intro z
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hR_P_comm, ih]
  -- Helper: if `P z₀ = z₀`, then `(Pequiv ^ k) z₀ = z₀` for all `k : ℤ`:
  have hPequiv_fix : ∀ {z₀}, kleinP (1 / 2) n₀ a z₀ = z₀ → ∀ k : ℤ, (Pequiv ^ k) z₀ = z₀ := by
    intro z₀ hz₀ k
    induction k using Int.induction_on with
    | zero => simp
    | succ m ih =>
      have : (Pequiv ^ ((m : ℤ) + 1)) z₀ = Pequiv ((Pequiv ^ (m : ℤ)) z₀) := by
        rw [add_comm, zpow_add, zpow_one]; rfl
      rw [this, ih, hPeq, hz₀]
    | pred m ih =>
      apply Pequiv.injective
      have hstep : Pequiv ((Pequiv ^ (-(m : ℤ) - 1)) z₀) = (Pequiv ^ (-(m : ℤ))) z₀ := by
        have : Pequiv ((Pequiv ^ (-(m : ℤ) - 1)) z₀) = (Pequiv ^ (1 + (-(m : ℤ) - 1))) z₀ := by
          rw [zpow_add, zpow_one]; rfl
        rw [this]; congr 2; ring
      rw [hstep, ih, hPeq, hz₀]
  -- Helper: if `P z₀ = z₀`, then `γT z₀` is periodic of period `sOfT z₀ (2π) > 0`!
  have hγT_periodic_of_fix : ∀ {z₀}, kleinP (1 / 2) n₀ a z₀ = z₀ →
      0 < sOfT z₀ (2 * Real.pi) ∧ Function.Periodic (γT z₀) (sOfT z₀ (2 * Real.pi)) ∧
      IsPeriodicOrbit XT (Set.range (γT z₀)) := by
    intro z₀ hz₀
    have hTpos : 0 < sOfT z₀ (2 * Real.pi) := by
      have hs0 : sOfT z₀ 0 = 0 := by unfold sOfT kleinSOfT; simp
      rw [← hs0]; exact (hsOfT_bij z₀).2.1 (by positivity)
    have hper : Function.Periodic (γT z₀) (sOfT z₀ (2 * Real.pi)) := by
      have hshift : IsIntegralCurve XT (fun s => γT z₀ (s + sOfT z₀ (2 * Real.pi))) :=
        isIntegralCurve_shift (hγT_ic z₀) (sOfT z₀ (2 * Real.pi))
      have h0 : γT z₀ (0 + sOfT z₀ (2 * Real.pi)) = γT z₀ 0 := by
        rw [zero_add]
        dsimp only [γT]
        rw [htOfS_left, htOfS_zero, hxOfT_zero]
        have h2pi := hxOfT_two_pi_mul z₀ 1
        simp only [Int.cast_one, one_mul, zpow_one, hPeq, hz₀] at h2pi
        rw [h2pi]
        exact (projT_eq_iff T2 eT _ _).mpr ⟨1, 0, by simp, by simp⟩
      have hfun := integralCurve_unique hshift (hγT_ic z₀) h0
      intro s; exact congrFun hfun s
    have hnc : ∃ t₁ t₂, γT z₀ t₁ ≠ γT z₀ t₂ := by
      refine ⟨0, sOfT z₀ Real.pi, fun heq => ?_⟩
      dsimp only [γT] at heq
      rw [htOfS_zero, htOfS_left] at heq
      obtain ⟨k₁, _, hk₁, _⟩ := (projT_eq_iff T2 eT _ _).mp heq
      have h1 : (1 : ℝ) + 2 * (k₁ : ℝ) = 0 := by
        have : Real.pi * (1 + 2 * (k₁ : ℝ)) = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left (ne_of_gt Real.pi_pos)
      have h2 : (1 : ℤ) + 2 * k₁ = 0 := by exact_mod_cast h1
      omega
    exact ⟨hTpos, hper, ⟨γT z₀, sOfT z₀ (2 * Real.pi), hTpos, hper, hnc, hγT_ic z₀, rfl⟩⟩
  -- Helper: if `P z₀ = z₀`, then `γK z₀` is periodic of period `sOfT z₀ (2π)` (and `sOfT z₀ π` if `R z₀ ≡ z₀`):
  have hγK_periodic_of_fix : ∀ {z₀}, kleinP (1 / 2) n₀ a z₀ = z₀ →
      0 < sOfT z₀ (2 * Real.pi) ∧ Function.Periodic (γK z₀) (sOfT z₀ (2 * Real.pi)) ∧
      IsPeriodicOrbit XK (Set.range (γK z₀)) := by
    intro z₀ hz₀
    obtain ⟨hTpos, hperT, _⟩ := hγT_periodic_of_fix hz₀
    have hper : Function.Periodic (γK z₀) (sOfT z₀ (2 * Real.pi)) := by
      intro s
      have h1 := hperT s
      dsimp only [γT, γK] at h1 ⊢
      obtain ⟨k₁, k₂, hk₁, hk₂⟩ := (projT_eq_iff T2 eT _ _).mp h1
      exact (projK_eq_iff K eK _ _).mpr (Or.inl ⟨k₁, k₂, hk₁, hk₂⟩)
    have hnc : ∃ t₁ t₂, γK z₀ t₁ ≠ γK z₀ t₂ := by
      refine ⟨0, sOfT z₀ (Real.pi / 2), fun heq => ?_⟩
      dsimp only [γK] at heq
      rw [htOfS_zero, htOfS_left] at heq
      rcases (projK_eq_iff K eK _ _).mp heq with ⟨k₁, _, hk₁, _⟩ | ⟨k₁, _, hk₁, _⟩
      · have h1 : (1 : ℝ) + 4 * (k₁ : ℝ) = 0 := by
          have : Real.pi * (1 + 4 * (k₁ : ℝ)) = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_left (ne_of_gt Real.pi_pos)
        have h2 : (1 : ℤ) + 4 * k₁ = 0 := by exact_mod_cast h1
        omega
      · have h1 : (3 : ℝ) + 4 * (k₁ : ℝ) = 0 := by
          have : Real.pi * (3 + 4 * (k₁ : ℝ)) = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_left (ne_of_gt Real.pi_pos)
        have h2 : (3 : ℤ) + 4 * k₁ = 0 := by exact_mod_cast h1
        omega
    exact ⟨hTpos, hper, ⟨γK z₀, sOfT z₀ (2 * Real.pi), hTpos, hper, hnc, hγK_ic z₀, rfl⟩⟩
  -- Complete classification of periodic orbits of `XT`:
  let FixP : Set ℝ := {z ∈ Ico (0 : ℝ) (2 * Real.pi) | kleinP (1 / 2) n₀ a z = z}
  have hXT_orbits_eq : {O : Set T2.carrier | IsPeriodicOrbit XT O} = (fun z => Set.range (γT z)) '' FixP := by
    ext O
    simp only [mem_setOf_eq, mem_image]
    constructor
    · rintro ⟨γ, T, hT, hper, _, hγ, rfl⟩
      obtain ⟨z₀, s₀, hs₀⟩ := hcover_T (γ 0)
      have hshift : IsIntegralCurve XT (fun s => γT z₀ (s + s₀)) := isIntegralCurve_shift (hγT_ic z₀) s₀
      have hfun : γ = fun s => γT z₀ (s + s₀) :=
        integralCurve_unique hγ hshift (show γ 0 = γT z₀ (0 + s₀) by rw [zero_add, hs₀])
      have hT_eq : γT z₀ T = γT z₀ 0 := by
        have h1 : γT z₀ (T + s₀) = γT z₀ s₀ := by
          have := hper 0; rw [hfun] at this; simpa [add_comm] using this
        have hshT : IsIntegralCurve XT (fun s => γT z₀ (s + T)) := isIntegralCurve_shift (hγT_ic z₀) T
        have huniq := integralCurve_unique hshT (hγT_ic z₀) (by simpa [add_comm] using h1)
        simpa using congrFun huniq 0
      dsimp only [γT] at hT_eq
      rw [htOfS_zero, hxOfT_zero] at hT_eq
      obtain ⟨k₁, k₂, hk₁, hk₂⟩ := (projT_eq_iff T2 eT _ _).mp hT_eq
      dsimp only at hk₁ hk₂
      rw [zero_add] at hk₁
      have ht_pos : 0 < tOfS z₀ T := by
        rw [← htOfS_zero z₀]; exact htOfS_mono z₀ hT
      have hk1_pos : 0 < k₁ := by
        have h1 : (0 : ℝ) < (k₁ : ℝ) := by nlinarith [Real.pi_pos]
        exact_mod_cast h1
      lift k₁ to ℕ using le_of_lt hk1_pos
      have hk1_nat_pos : 0 < k₁ := by exact_mod_cast hk1_pos
      rw [hk₁, hxOfT_two_pi_mul, hPequiv_nat] at hk₂
      have hfix : kleinP (1 / 2) n₀ a z₀ = z₀ :=
        (circle_lift_no_higher_period hP_mono hP_per hz_star hk1_nat_pos hk₂).2
      refine ⟨modTwoPi z₀, ⟨modTwoPi_mem z₀, ?_⟩, ?_⟩
      · unfold modTwoPi
        have h1 := circle_lift_add_int hP_per (-⌊z₀ / (2 * Real.pi)⌋) z₀
        simp only [Int.cast_neg, neg_mul, ← sub_eq_add_neg] at h1
        rw [h1, hfix]
      · -- Show `Set.range (γT (modTwoPi z₀)) = Set.range γ`:
        have hrange_shift : Set.range γ = Set.range (γT z₀) := by
          rw [hfun]
          ext y; simp only [mem_range]
          exact ⟨fun ⟨s, hs⟩ => ⟨s + s₀, hs⟩, fun ⟨s, hs⟩ => ⟨s - s₀, by simpa [sub_add_cancel] using hs⟩⟩
        rw [hrange_shift]
        have hγ_eq : γT (modTwoPi z₀) = γT z₀ := by
          refine integralCurve_unique (t₀ := 0) (hγT_ic (modTwoPi z₀)) (hγT_ic z₀) ?_
          dsimp only [γT]
          rw [htOfS_zero, htOfS_zero, hxOfT_zero, hxOfT_zero]
          exact (projT_eq_iff T2 eT _ _).mpr ⟨0, -⌊z₀ / (2 * Real.pi)⌋, by simp, by
            unfold modTwoPi; push_cast; ring⟩
        rw [hγ_eq]
    · rintro ⟨z₀, ⟨_, hz₀⟩, rfl⟩
      exact (hγT_periodic_of_fix hz₀).2.2
  -- Injectivity of `z ↦ Set.range (γT z)` on `FixP`:
  have hγT_inj : Set.InjOn (fun z => Set.range (γT z)) FixP := by
    intro z₁ hz₁ z₂ hz₂ hrange
    dsimp only at hrange
    have hmem : γT z₁ 0 ∈ Set.range (γT z₂) := by rw [← hrange]; exact ⟨0, rfl⟩
    obtain ⟨s, hs⟩ := hmem
    dsimp only [γT] at hs
    rw [htOfS_zero, hxOfT_zero] at hs
    obtain ⟨k₁, k₂, hk₁, hk₂⟩ := (projT_eq_iff T2 eT _ _).mp hs
    dsimp only at hk₁ hk₂
    rw [zero_add] at hk₁
    rw [hk₁, hxOfT_two_pi_mul, hPequiv_fix hz₂.2] at hk₂
    exact (add_int_mul_two_pi_eq_of_mem_Ico hz₂.1 hz₁.1 hk₂).1.symm
  have hXT_card : {O : Set T2.carrier | IsPeriodicOrbit XT O}.encard = (2 * n : ℕ∞) := by
    rw [hXT_orbits_eq, hγT_inj.encard_image, hcard_P, ← hn_eq]
    push_cast; rfl
  -- Every periodic orbit of `XT` is hyperbolic:
  have hXT_fin : {O : Set T2.carrier | IsPeriodicOrbit XT O}.Finite := by
    rw [← Set.encard_lt_top_iff, hXT_card]; exact WithTop.coe_lt_top _
  have hXT_hyp : ∀ O, IsPeriodicOrbit XT O → IsHyperbolicPeriodicOrbit XT O := by
    intro O hO
    refine ⟨isIsolatedPeriodicOrbit_of_finite_all hXT_fin hO, ?_⟩
    have hO' : O ∈ (fun z => Set.range (γT z)) '' FixP := by rw [← hXT_orbits_eq]; exact hO
    obtain ⟨z₀, hz₀, rfl⟩ := hO'
    -- Pick chart `i` containing `projT (0, z₀)`:
    obtain ⟨i, hi⟩ : ∃ i : T2.idx, projT T2 eT (0, z₀) ∈ T2.dom i :=
      Set.mem_iUnion.mp (by rw [T2.cover]; exact mem_univ _)
    set u₀ : Fin 2 → ℝ := T2.toFun i (projT T2 eT (0, z₀))
    have hu₀_mem : u₀ ∈ T2.target i := T2.mapsTo_toFun i hi
    have hu₀_proj : projT T2 eT (u₀ 0, u₀ 1) = projT T2 eT (0, z₀) := by
      change eT.symm ((u₀ 0 : AddCircle (2 * Real.pi)), (u₀ 1 : AddCircle (2 * Real.pi))) = projT T2 eT (0, z₀)
      rw [← heT i _ hu₀_mem, eT.symm_apply_apply]; dsimp only [u₀]; exact T2.left_inv i hi
    obtain ⟨ku1, ku2, hku1, hku2⟩ := (projT_eq_iff T2 eT _ _).mp hu₀_proj
    dsimp only at hku1 hku2
    rw [zero_add] at hku1
    let σ : ℝ → Fin 2 → ℝ := fun s => ![u₀ 0, u₀ 1 + s]
    have hσ_cont : Continuous σ := by
      rw [continuous_pi_iff]; intro idx; fin_cases idx
      · exact continuous_const
      · exact continuous_const.add continuous_id
    have hσ_0 : σ 0 = u₀ := by ext idx; fin_cases idx <;> simp [σ]
    obtain ⟨δ₁, hδ1_pos, hδ1⟩ := Metric.isOpen_iff.mp ((T2.target_open i).preimage hσ_cont) 0
      (by simpa [hσ_0] using hu₀_mem)
    set δ : ℝ := min δ₁ (Real.pi / 2)
    have hδ_pos : 0 < δ := lt_min hδ1_pos (by positivity)
    let r : ℝ → ℝ := fun s => kleinP (1 / 2) n₀ a (z₀ + s) - z₀
    have hr_cont : Continuous r := (hP_diff.continuous.comp (continuous_const.add continuous_id)).sub continuous_const
    have hr0 : r 0 = 0 := by dsimp only [r]; rw [add_zero, hz₀.2, sub_self]
    obtain ⟨δ₂, hδ2_pos, hδ2⟩ := Metric.continuousAt_iff.mp hr_cont.continuousAt δ hδ_pos
    set δ' : ℝ := min δ δ₂
    have hδ'_pos : 0 < δ' := lt_min hδ_pos hδ2_pos
    -- Continuity of `τ(s) := sOfT (z₀ + s) (2π)` on `ℝ`:
    let τ : ℝ → ℝ := fun s => sOfT (z₀ + s) (2 * Real.pi)
    have hτ_cont : Continuous τ :=
      kleinSOfT_continuous_z0 hc0 hc1 n₀ ha_pos hM1 hH_lip hcontr Pequiv hPeq z₀ ⟨by positivity, le_rfl⟩
    have hr_deriv : deriv r 0 = deriv (kleinP (1 / 2) n₀ a) z₀ := by
      have hd : HasDerivAt r (deriv (kleinP (1 / 2) n₀ a) z₀) 0 := by
        have h1 := ((hP_diff (z₀ + 0)).hasDerivAt.comp 0 ((hasDerivAt_id' 0).const_add z₀)).sub_const z₀
        simpa [r, Function.comp_def, add_zero, mul_one] using h1
      exact hd.deriv
    refine ⟨r, δ, ?_, ?_⟩
    · refine ⟨hδ_pos, δ', hδ'_pos, min_le_left _ _, ?_, hr0, ?_, i, σ, τ, fun s => γT (z₀ + s),
        ?_, ?_, ?_, ?_, hτ_cont.continuousOn, ?_, ?_, ?_,
        by simpa [τ, add_zero] using (hγT_periodic_of_fix hz₀.2).2.1, by simp [add_zero]⟩
      · intro s _
        exact ((hP_an (z₀ + s) (mem_univ _)).comp (analyticAt_const.add analyticAt_id)).sub analyticAt_const
      · rw [hr_deriv]; exact ne_of_gt (hhyp_P z₀ hz₀.2).1
      · intro s hs
        apply hδ1
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
        exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hs.1,
               lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
      · intro s _
        exact analyticAt_fin2 analyticAt_const (analyticAt_const.add analyticAt_id)
      · rw [hσ_0]; dsimp only [u₀]; rw [T2.left_inv i hi]
        exact ⟨0, by dsimp only [γT]; rw [htOfS_zero, hxOfT_zero]⟩
      · have hσ_d : HasDerivAt σ ![0, 1] 0 :=
          hasDerivAt_fin2 (hasDerivAt_const (0 : ℝ) (u₀ 0)) ((hasDerivAt_id (0 : ℝ)).const_add (u₀ 1))
        rw [hσ_d.deriv, hXT_local]
        unfold det2
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul, zero_sub, neg_ne_zero]
        exact ne_of_gt (kleinTdot_pos hc0 hc1 hε_pos ha_pos _ _)
      · intro s _
        dsimp only [τ]
        have hs0 : sOfT (z₀ + s) 0 = 0 := by unfold sOfT kleinSOfT; simp
        rw [← hs0]; exact (hsOfT_bij (z₀ + s)).2.1 (by positivity)
      · intro s hs
        have h1 : dist (r s) (r 0) < δ := hδ2 (by
          rw [Real.dist_eq, sub_zero, abs_lt]
          exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hs.1,
                 lt_of_lt_of_le hs.2 (min_le_right _ _)⟩)
        rw [hr0, Real.dist_eq, sub_zero, abs_lt] at h1
        exact h1
      · intro s hs
        have hinv_σ : ∀ y ∈ Ioo (-δ) δ, T2.invFun i (σ y) = projT T2 eT (0, z₀ + y) := by
          intro y hy
          have hσy : σ y ∈ T2.target i := hδ1 (by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
            exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hy.1,
                   lt_of_lt_of_le hy.2 (min_le_left _ _)⟩)
          apply eT.injective
          rw [heT i _ hσy]
          unfold projT
          rw [eT.apply_symm_apply, Prod.mk.injEq, modTwoPi_eq_iff_addCircle, modTwoPi_eq_iff_addCircle]
          exact ⟨⟨ku1, by simp [σ, hku1]⟩, ⟨ku2, by simp [σ, hku2]; ring⟩⟩
        have hs_mem : s ∈ Ioo (-δ) δ :=
          ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
        have hrs_mem : r s ∈ Ioo (-δ) δ := by
          have h1 : dist (r s) (r 0) < δ := hδ2 (by
            rw [Real.dist_eq, sub_zero, abs_lt]
            exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hs.1,
                   lt_of_lt_of_le hs.2 (min_le_right _ _)⟩)
          rw [hr0, Real.dist_eq, sub_zero, abs_lt] at h1; exact h1
        refine ⟨hγT_ic (z₀ + s), ?_, ?_, ?_⟩
        · rw [hinv_σ s hs_mem]; dsimp only [γT]; rw [htOfS_zero, hxOfT_zero]
        · rw [hinv_σ (r s) hrs_mem]
          dsimp only [γT, τ]
          rw [htOfS_left]
          have h2pi := hxOfT_two_pi_mul (z₀ + s) 1
          simp only [Int.cast_one, one_mul, zpow_one, hPeq] at h2pi
          rw [h2pi]
          exact (projT_eq_iff T2 eT _ _).mpr ⟨1, 0, by simp, by dsimp only [r]; ring⟩
        · intro u hu hmem
          rcases hmem with ⟨_, ⟨y, hy, rfl⟩, hy_eq⟩
          rw [hinv_σ y hy] at hy_eq
          dsimp only [γT] at hy_eq
          obtain ⟨k₁, _, hk₁, _⟩ := (projT_eq_iff T2 eT _ _).mp hy_eq.symm
          dsimp only at hk₁
          rw [zero_add] at hk₁
          have ht_gt : 0 < tOfS (z₀ + s) u := by rw [← htOfS_zero (z₀ + s)]; exact htOfS_mono (z₀ + s) hu.1
          have ht_lt : tOfS (z₀ + s) u < 2 * Real.pi := by
            have := htOfS_mono (z₀ + s) hu.2; dsimp only [τ] at this; rw [htOfS_left] at this; exact this
          rw [hk₁] at ht_gt ht_lt
          have h1 : 0 < k₁ := by exact_mod_cast (show (0 : ℝ) < (k₁ : ℝ) by nlinarith [Real.pi_pos])
          have h2 : k₁ < 1 := by exact_mod_cast (show (k₁ : ℝ) < 1 by nlinarith [Real.pi_pos])
          omega
    · rw [hr_deriv, abs_of_pos (hhyp_P z₀ hz₀.2).1]
      exact (hhyp_P z₀ hz₀.2).2
  -- Now complete classification, hyperbolicity, and separation on `K`:
  let Rbar : ℝ → ℝ := fun z => modTwoPi (kleinR (1 / 2) n₀ a z)
  have hFixP_fin : FixP.Finite := by
    rw [← Set.encard_lt_top_iff, hcard_P]; exact WithTop.coe_lt_top _
  let FixPFin : Finset ℝ := hFixP_fin.toFinset
  have hFixPFin_card : FixPFin.card = 2 * n := by
    have h1 : (FixPFin.card : ℕ∞) = FixP.encard := by
      rw [← Set.encard_coe_eq_coe_finsetCard]; simp [FixPFin]
    have h2 : (2 * (n₀ + 1) : ℕ∞) = ((2 * n : ℕ) : ℕ∞) := by
      rw [← hn_eq]; push_cast; rfl
    rw [hcard_P, h2] at h1
    exact_mod_cast h1
  have hRbar_maps : ∀ z ∈ FixPFin, Rbar z ∈ FixPFin := by
    intro z hz
    have hz' : z ∈ FixP := (Set.Finite.mem_toFinset hFixP_fin).mp hz
    rw [Set.Finite.mem_toFinset]
    refine ⟨modTwoPi_mem _, ?_⟩
    unfold Rbar modTwoPi
    have h1 := circle_lift_add_int hP_per (-⌊kleinR (1 / 2) n₀ a z / (2 * Real.pi)⌋) (kleinR (1 / 2) n₀ a z)
    simp only [Int.cast_neg, neg_mul, ← sub_eq_add_neg] at h1
    rw [h1, ← hR_P_comm, hz'.2]
  have hRbar_inv : ∀ z ∈ FixPFin, Rbar (Rbar z) = z := by
    intro z hz
    have hz' : z ∈ FixP := (Set.Finite.mem_toFinset hFixP_fin).mp hz
    unfold Rbar
    set m : ℤ := ⌊kleinR (1 / 2) n₀ a z / (2 * Real.pi)⌋
    have h1 : modTwoPi (kleinR (1 / 2) n₀ a z) = kleinR (1 / 2) n₀ a z + ((-m : ℤ) : ℝ) * (2 * Real.pi) := by
      unfold modTwoPi; push_cast; ring
    rw [h1, circle_antilift_add_int hR_per, hRR, hz'.2]
    have h2 : z - ((-m : ℤ) : ℝ) * (2 * Real.pi) = z + (m : ℝ) * (2 * Real.pi) := by push_cast; ring
    rw [h2, modTwoPi_add_int, modTwoPi_eq_self hz'.1]
  have hR_cont : Continuous (kleinR (1 / 2) n₀ a) :=
    continuous_iff_continuousAt.mpr fun z => (hR_an z (mem_univ _)).continuousAt
  obtain ⟨z_a, z_b, k₀, hza_ge, hza_lt_zb, hzb_lt, hRza, hRzb, hRfix_iff⟩ :=
    circle_antilift_exact_two_fixed hR_cont hR_anti hR_per
  have hza_mem : z_a ∈ FixPFin := by
    rw [Set.Finite.mem_toFinset]
    refine ⟨⟨hza_ge, lt_trans hza_lt_zb hzb_lt⟩, ?_⟩
    rw [← hRR, hRza, circle_antilift_add_int hR_per, hRza]; ring
  have hzb_mem : z_b ∈ FixPFin := by
    rw [Set.Finite.mem_toFinset]
    refine ⟨⟨le_trans hza_ge (le_of_lt hza_lt_zb), hzb_lt⟩, ?_⟩
    rw [← hRR, hRzb, circle_antilift_add_int hR_per, hRzb]; ring
  have hRbar_fix : ∀ z ∈ FixPFin, Rbar z = z ↔ z = z_a ∨ z = z_b := by
    intro z hz
    have hz' : z ∈ FixP := (Set.Finite.mem_toFinset hFixP_fin).mp hz
    rw [← hRfix_iff z hz'.1]
    unfold Rbar
    conv_lhs => rhs; rw [← modTwoPi_eq_self hz'.1]
    rw [modTwoPi_eq_iff]
  obtain ⟨hOall_card, hO2_card⟩ := involution_orbit_counts FixPFin Rbar n hn hFixPFin_card
    hRbar_maps hRbar_inv z_a z_b hza_mem hzb_mem (ne_of_lt hza_lt_zb) hRbar_fix
  -- Periodic orbits of `XK` are exactly `Set.range (γK z)` for `z ∈ FixP`:
  have hXK_orbits_eq : {O : Set K.carrier | IsPeriodicOrbit XK O} = (fun z => Set.range (γK z)) '' FixP := by
    ext O
    simp only [mem_setOf_eq, mem_image]
    constructor
    · rintro ⟨γ, T, hT, hper, _, hγ, rfl⟩
      obtain ⟨z₀, s₀, hs₀⟩ := hcover_K (γ 0)
      have hshift : IsIntegralCurve XK (fun s => γK z₀ (s + s₀)) := isIntegralCurve_shift (hγK_ic z₀) s₀
      have hfun : γ = fun s => γK z₀ (s + s₀) :=
        integralCurve_unique hγ hshift (show γ 0 = γK z₀ (0 + s₀) by rw [zero_add, hs₀])
      have hT_eq : γK z₀ T = γK z₀ 0 := by
        have h1 : γK z₀ (T + s₀) = γK z₀ s₀ := by
          have := hper 0; rw [hfun] at this; simpa [add_comm] using this
        have hshT : IsIntegralCurve XK (fun s => γK z₀ (s + T)) := isIntegralCurve_shift (hγK_ic z₀) T
        have huniq := integralCurve_unique hshT (hγK_ic z₀) (by simpa [add_comm] using h1)
        simpa using congrFun huniq 0
      dsimp only [γK] at hT_eq
      rw [htOfS_zero, hxOfT_zero] at hT_eq
      have ht_pos : 0 < tOfS z₀ T := by rw [← htOfS_zero z₀]; exact htOfS_mono z₀ hT
      have hfix : kleinP (1 / 2) n₀ a z₀ = z₀ := by
        rcases (projK_eq_iff K eK _ _).mp hT_eq with ⟨k₁, k₂, hk₁, hk₂⟩ | ⟨k₁, k₂, hk₁, hk₂⟩
        · dsimp only at hk₁ hk₂; rw [zero_add] at hk₁
          have hk1_pos : 0 < k₁ := by exact_mod_cast (show (0 : ℝ) < (k₁ : ℝ) by nlinarith [Real.pi_pos])
          lift k₁ to ℕ using le_of_lt hk1_pos
          have hk1_nat_pos : 0 < k₁ := by exact_mod_cast hk1_pos
          rw [hk₁, hxOfT_two_pi_mul, hPequiv_nat] at hk₂
          exact (circle_lift_no_higher_period hP_mono hP_per hz_star hk1_nat_pos hk₂).2
        · dsimp only at hk₁ hk₂; rw [zero_add] at hk₁
          have hk1_ge : 0 ≤ k₁ := by
            have : -(1 / 2 : ℝ) < (k₁ : ℝ) := by nlinarith [Real.pi_pos]
            have : (-1 : ℤ) < k₁ := by exact_mod_cast (show (-1 : ℝ) < (k₁ : ℝ) by linarith)
            omega
          lift k₁ to ℕ using hk1_ge
          rw [hk₁, hxOfT_pi_add, hPequiv_nat] at hk₂
          -- `-R(P^[k₁] z₀) = -z₀ + 2π k₂`, so `R(P^[k₁] z₀) = z₀ + (-k₂) * 2π`:
          have hR_eq : kleinR (1 / 2) n₀ a ((kleinP (1 / 2) n₀ a)^[k₁] z₀) =
              z₀ + ((-k₂ : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; linarith
          -- Apply `R ∘ P^[k₁]` to both sides:
          have hP2k1 : (kleinP (1 / 2) n₀ a)^[2 * k₁ + 1] z₀ = z₀ := by
            have hstep1 : kleinR (1 / 2) n₀ a ((kleinP (1 / 2) n₀ a)^[k₁]
                (kleinR (1 / 2) n₀ a ((kleinP (1 / 2) n₀ a)^[k₁] z₀))) = z₀ := by
              calc kleinR (1 / 2) n₀ a ((kleinP (1 / 2) n₀ a)^[k₁]
                      (kleinR (1 / 2) n₀ a ((kleinP (1 / 2) n₀ a)^[k₁] z₀)))
                  = kleinR (1 / 2) n₀ a ((kleinP (1 / 2) n₀ a)^[k₁] (z₀ + ((-k₂ : ℤ) : ℝ) * (2 * Real.pi))) := by
                      rw [hR_eq]
                _ = kleinR (1 / 2) n₀ a ((kleinP (1 / 2) n₀ a)^[k₁] z₀) - ((-k₂ : ℤ) : ℝ) * (2 * Real.pi) := by
                      rw [circle_lift_iterate_add_int hP_per, circle_antilift_add_int hR_per]
                _ = z₀ := by rw [hR_eq]; ring
            rw [← hR_Piter_comm, hRR, ← Function.iterate_succ_apply' (kleinP (1 / 2) n₀ a),
              ← Function.iterate_add_apply] at hstep1
            have hidx : k₁ + 1 + k₁ = 2 * k₁ + 1 := by omega
            rw [hidx] at hstep1
            exact hstep1
          exact (circle_lift_no_higher_period hP_mono hP_per hz_star (Nat.succ_pos _) (by
            simpa using hP2k1 : (kleinP (1 / 2) n₀ a)^[2 * k₁ + 1] z₀ = z₀ + ((0 : ℤ) : ℝ) * (2 * Real.pi))).2
      refine ⟨modTwoPi z₀, ⟨modTwoPi_mem z₀, ?_⟩, ?_⟩
      · unfold modTwoPi
        have h1 := circle_lift_add_int hP_per (-⌊z₀ / (2 * Real.pi)⌋) z₀
        simp only [Int.cast_neg, neg_mul, ← sub_eq_add_neg] at h1
        rw [h1, hfix]
      · have hrange_shift : Set.range γ = Set.range (γK z₀) := by
          rw [hfun]; ext y; simp only [mem_range]
          exact ⟨fun ⟨s, hs⟩ => ⟨s + s₀, hs⟩, fun ⟨s, hs⟩ => ⟨s - s₀, by simpa [sub_add_cancel] using hs⟩⟩
        rw [hrange_shift]
        have hγ_eq : γK (modTwoPi z₀) = γK z₀ := by
          refine integralCurve_unique (t₀ := 0) (hγK_ic (modTwoPi z₀)) (hγK_ic z₀) ?_
          dsimp only [γK]; rw [htOfS_zero, htOfS_zero, hxOfT_zero, hxOfT_zero]
          exact (projK_eq_iff K eK _ _).mpr (Or.inl ⟨0, -⌊z₀ / (2 * Real.pi)⌋, by simp, by
            unfold modTwoPi; push_cast; ring⟩)
        rw [hγ_eq]
    · rintro ⟨z₀, ⟨_, hz₀⟩, rfl⟩
      exact (hγK_periodic_of_fix hz₀).2.2
  -- Equivalence of `Set.range (γK z₁) = Set.range (γK z₂)` with `{z₁, Rbar z₁} = {z₂, Rbar z₂}` on `FixP`:
  have hγK_range_eq_iff : ∀ z₁ ∈ FixP, ∀ z₂ ∈ FixP,
      Set.range (γK z₁) = Set.range (γK z₂) ↔ ({z₁, Rbar z₁} : Finset ℝ) = {z₂, Rbar z₂} := by
    intro z₁ hz₁ z₂ hz₂
    have hz1F : z₁ ∈ FixPFin := (Set.Finite.mem_toFinset hFixP_fin).mpr hz₁
    have hz2F : z₂ ∈ FixPFin := (Set.Finite.mem_toFinset hFixP_fin).mpr hz₂
    constructor
    · intro hrange
      have hmem : γK z₁ 0 ∈ Set.range (γK z₂) := by rw [← hrange]; exact ⟨0, rfl⟩
      obtain ⟨s, hs⟩ := hmem
      dsimp only [γK] at hs
      rw [htOfS_zero, hxOfT_zero] at hs
      rcases (projK_eq_iff K eK _ _).mp hs with ⟨k₁, k₂, hk₁, hk₂⟩ | ⟨k₁, k₂, hk₁, hk₂⟩
      · dsimp only at hk₁ hk₂; rw [zero_add] at hk₁
        rw [hk₁, hxOfT_two_pi_mul, hPequiv_fix hz₂.2] at hk₂
        have heq := (add_int_mul_two_pi_eq_of_mem_Ico hz₂.1 hz₁.1 hk₂).1
        rw [heq]
      · dsimp only at hk₁ hk₂; rw [zero_add] at hk₁
        rw [hk₁, hxOfT_pi_add, hPequiv_fix hz₂.2] at hk₂
        have h1 : kleinR (1 / 2) n₀ a z₂ = z₁ + ((-k₂ : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; linarith
        have hR2 : Rbar z₂ = z₁ := by
          unfold Rbar
          rw [h1, modTwoPi_add_int, modTwoPi_eq_self hz₁.1]
        have hR1 : Rbar z₁ = z₂ := by rw [← hR2, hRbar_inv z₂ hz2F]
        rw [hR1, hR2, Finset.pair_comm]
    · intro hpair
      have hmem : z₁ ∈ ({z₂, Rbar z₂} : Finset ℝ) := hpair ▸ Finset.mem_insert_self z₁ {Rbar z₁}
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · rfl
      · -- Show `Set.range (γK (Rbar z₂)) = Set.range (γK z₂)`:
        have hhit : γK z₂ (sOfT z₂ Real.pi) = γK (Rbar z₂) 0 := by
          dsimp only [γK]
          rw [htOfS_left, htOfS_zero, hxOfT_zero]
          have hpi := hxOfT_pi_add z₂ 0
          simp only [Int.cast_zero, zero_mul, add_zero, zpow_zero, Equiv.Perm.coe_one, id_eq] at hpi
          rw [hpi]
          refine (projK_eq_iff K eK _ _).mpr (Or.inr ⟨0, -⌊kleinR (1 / 2) n₀ a z₂ / (2 * Real.pi)⌋, by simp, ?_⟩)
          unfold Rbar modTwoPi; push_cast; ring
        have hsh : IsIntegralCurve XK (fun s => γK z₂ (s + sOfT z₂ Real.pi)) :=
          isIntegralCurve_shift (hγK_ic z₂) (sOfT z₂ Real.pi)
        have hfun := integralCurve_unique hsh (hγK_ic (Rbar z₂))
          (show γK z₂ (0 + sOfT z₂ Real.pi) = γK (Rbar z₂) 0 by rw [zero_add]; exact hhit)
        ext y; simp only [mem_range]
        constructor
        · rintro ⟨s, rfl⟩; exact ⟨s + sOfT z₂ Real.pi, congrFun hfun s⟩
        · rintro ⟨s, rfl⟩; exact ⟨s - sOfT z₂ Real.pi, by simpa [sub_add_cancel] using (congrFun hfun (s - sOfT z₂ Real.pi)).symm⟩
  -- Count of ALL periodic orbits on `K` is `n + 1`:
  have hXK_card : {O : Set K.carrier | IsPeriodicOrbit XK O}.encard = (n + 1 : ℕ∞) := by
    let Oall : Finset (Finset ℝ) := FixPFin.image (fun z => ({z, Rbar z} : Finset ℝ))
    let f : Finset ℝ → Set K.carrier := fun C =>
      if h : ∃ z ∈ FixP, ({z, Rbar z} : Finset ℝ) = C then Set.range (γK (Classical.choose h)) else ∅
    have hf_img : f '' (Oall : Set (Finset ℝ)) = {O : Set K.carrier | IsPeriodicOrbit XK O} := by
      rw [hXK_orbits_eq]
      ext O; simp only [mem_image, Finset.mem_coe, Oall, Finset.mem_image]
      constructor
      · rintro ⟨C, ⟨z, hz, rfl⟩, rfl⟩
        have hz' : z ∈ FixP := (Set.Finite.mem_toFinset hFixP_fin).mp hz
        have hex : ∃ w ∈ FixP, ({w, Rbar w} : Finset ℝ) = {z, Rbar z} := ⟨z, hz', rfl⟩
        dsimp only [f]; rw [dif_pos hex]
        exact ⟨Classical.choose hex, (Classical.choose_spec hex).1, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        have hzF : z ∈ FixPFin := (Set.Finite.mem_toFinset hFixP_fin).mpr hz
        refine ⟨{z, Rbar z}, ⟨z, hzF, rfl⟩, ?_⟩
        have hex : ∃ w ∈ FixP, ({w, Rbar w} : Finset ℝ) = {z, Rbar z} := ⟨z, hz, rfl⟩
        dsimp only [f]; rw [dif_pos hex]
        exact (hγK_range_eq_iff _ (Classical.choose_spec hex).1 z hz).mpr (Classical.choose_spec hex).2
    have hf_inj : Set.InjOn f (Oall : Set (Finset ℝ)) := by
      intro C₁ hC₁ C₂ hC₂ hfeq
      obtain ⟨z₁, hz₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hC₁)
      obtain ⟨z₂, hz₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hC₂)
      have hz1' : z₁ ∈ FixP := (Set.Finite.mem_toFinset hFixP_fin).mp hz₁
      have hz2' : z₂ ∈ FixP := (Set.Finite.mem_toFinset hFixP_fin).mp hz₂
      have hex1 : ∃ w ∈ FixP, ({w, Rbar w} : Finset ℝ) = {z₁, Rbar z₁} := ⟨z₁, hz1', rfl⟩
      have hex2 : ∃ w ∈ FixP, ({w, Rbar w} : Finset ℝ) = {z₂, Rbar z₂} := ⟨z₂, hz2', rfl⟩
      dsimp only [f] at hfeq
      rw [dif_pos hex1, dif_pos hex2] at hfeq
      have heq := (hγK_range_eq_iff _ (Classical.choose_spec hex1).1 _ (Classical.choose_spec hex2).1).mp hfeq
      rw [(Classical.choose_spec hex1).2, (Classical.choose_spec hex2).2] at heq
      exact heq
    rw [← hf_img, hf_inj.encard_image, Set.encard_coe_eq_coe_finsetCard, hOall_card]
    push_cast; rfl
  -- Every periodic orbit of `XK` is hyperbolic:
  have hXK_fin : {O : Set K.carrier | IsPeriodicOrbit XK O}.Finite := by
    rw [← Set.encard_lt_top_iff, hXK_card]; exact WithTop.coe_lt_top _
  have hXK_hyp : ∀ O, IsPeriodicOrbit XK O → IsHyperbolicPeriodicOrbit XK O := by
    intro O hO
    refine ⟨isIsolatedPeriodicOrbit_of_finite_all hXK_fin hO, ?_⟩
    have hO' : O ∈ (fun z => Set.range (γK z)) '' FixP := by rw [← hXK_orbits_eq]; exact hO
    obtain ⟨z₀, hz₀, rfl⟩ := hO'
    -- Pick chart `j` of `K` containing `projK (0, z₀)`:
    obtain ⟨j, hj⟩ : ∃ j : K.idx, projK K eK (0, z₀) ∈ K.dom j :=
      Set.mem_iUnion.mp (by rw [K.cover]; exact mem_univ _)
    set v₀ : Fin 2 → ℝ := K.toFun j (projK K eK (0, z₀))
    have hv₀_mem : v₀ ∈ K.target j := K.mapsTo_toFun j hj
    have hv₀_proj : projK K eK (v₀ 0, v₀ 1) = projK K eK (0, z₀) := by
      change eK.symm (Quotient.mk kleinSetoid ((v₀ 0 : AddCircle (2 * Real.pi)), (v₀ 1 : AddCircle (2 * Real.pi)))) =
        projK K eK (0, z₀)
      rw [← heK j _ hv₀_mem, eK.symm_apply_apply]; dsimp only [v₀]; exact K.left_inv j hj
    -- Build affine transverse section `σ` with `K.invFun j (σ y) = projK (0, z₀ + y)`:
    have hsec_data : ∃ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) ∧
        ∀ y : ℝ, projK K eK (v₀ 0, v₀ 1 + sgn * y) = projK K eK (0, z₀ + y) := by
      rcases (projK_eq_iff K eK _ _).mp hv₀_proj with ⟨k₁, k₂, hk₁, hk₂⟩ | ⟨k₁, k₂, hk₁, hk₂⟩
      · dsimp only at hk₁ hk₂
        refine ⟨1, Or.inl rfl, fun y => (projK_eq_iff K eK _ _).mpr (Or.inl ⟨k₁, k₂, hk₁, ?_⟩)⟩
        dsimp only; linarith
      · dsimp only at hk₁ hk₂
        refine ⟨-1, Or.inr rfl, fun y => (projK_eq_iff K eK _ _).mpr (Or.inr ⟨k₁, k₂, hk₁, ?_⟩)⟩
        dsimp only; linarith
    obtain ⟨sgn, hsgn, hsec_proj⟩ := hsec_data
    let σ : ℝ → Fin 2 → ℝ := fun y => ![v₀ 0, v₀ 1 + sgn * y]
    have hσ_cont : Continuous σ := by
      rw [continuous_pi_iff]; intro idx; fin_cases idx
      · exact continuous_const
      · exact continuous_const.add (continuous_const.mul continuous_id)
    have hσ_0 : σ 0 = v₀ := by ext idx; fin_cases idx <;> simp [σ]
    obtain ⟨δ₁, hδ1_pos, hδ1⟩ := Metric.isOpen_iff.mp ((K.target_open j).preimage hσ_cont) 0
      (by simpa [hσ_0] using hv₀_mem)
    -- Continuity helper for `s ↦ sOfT (z₀ + s) T0` for any `T0 ∈ [0, 2π]`:
    have hsOfT_cont_param : ∀ T0 ∈ Icc (0 : ℝ) (2 * Real.pi), Continuous (fun s => sOfT (z₀ + s) T0) :=
      fun T0 hT0 => kleinSOfT_continuous_z0 hc0 hc1 n₀ ha_pos hM1 hH_lip hcontr Pequiv hPeq z₀ hT0
    have hinv_σ : ∀ δ > 0, δ ≤ δ₁ → ∀ y ∈ Ioo (-δ) δ, K.invFun j (σ y) = projK K eK (0, z₀ + y) := by
      intro δ _ hδle y hy
      have hσy : σ y ∈ K.target j := hδ1 (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)
      apply eK.injective
      rw [heK j _ hσy]
      have := congrArg eK (hsec_proj y)
      unfold projK at this
      rw [eK.apply_symm_apply, eK.apply_symm_apply] at this
      simpa [σ, projK] using this
    have hdet_σ : det2 (deriv σ 0) (XK.localVec j (σ 0)) ≠ 0 := by
      have hσ_d : HasDerivAt σ ![0, sgn] 0 :=
        hasDerivAt_fin2 (hasDerivAt_const (0 : ℝ) (v₀ 0))
          (by simpa using ((hasDerivAt_id (0 : ℝ)).const_mul sgn).const_add (v₀ 1))
      rw [hσ_d.deriv, hXK_local]
      unfold det2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_sub, neg_ne_zero]
      have hsgn_ne : sgn ≠ 0 := by rcases hsgn with rfl | rfl <;> norm_num
      exact mul_ne_zero hsgn_ne (ne_of_gt (kleinTdot_pos hc0 hc1 hε_pos ha_pos _ _))
    -- Split into Case A (`Rbar z₀ = z₀`, one-sided, half-return `R`) vs Case B (`Rbar z₀ ≠ z₀`, two-sided, return `P`):
    by_cases hRfix : Rbar z₀ = z₀
    · -- Case A: `R z₀ = z₀ + 2π m` for some `m : ℤ`:
      obtain ⟨m, hm⟩ : ∃ m : ℤ, kleinR (1 / 2) n₀ a z₀ = z₀ + (m : ℝ) * (2 * Real.pi) := by
        have h1 : modTwoPi (kleinR (1 / 2) n₀ a z₀) = modTwoPi z₀ := by
          rw [modTwoPi_eq_self hz₀.1]; exact hRfix
        exact (modTwoPi_eq_iff _ _).mp h1
      set δ : ℝ := min δ₁ (Real.pi / 2)
      have hδ_pos : 0 < δ := lt_min hδ1_pos (by positivity)
      let r : ℝ → ℝ := fun s => kleinR (1 / 2) n₀ a (z₀ + s) - (z₀ + (m : ℝ) * (2 * Real.pi))
      have hr0 : r 0 = 0 := by dsimp only [r]; rw [add_zero, hm, sub_self]
      have hr_cont : Continuous r := (hR_cont.comp (continuous_const.add continuous_id)).sub continuous_const
      obtain ⟨δ₂, hδ2_pos, hδ2⟩ := Metric.continuousAt_iff.mp hr_cont.continuousAt δ hδ_pos
      set δ' : ℝ := min δ δ₂
      have hδ'_pos : 0 < δ' := lt_min hδ_pos hδ2_pos
      -- `(deriv r 0)^2 = deriv P z₀`:
      have hR_diff : Differentiable ℝ (kleinR (1 / 2) n₀ a) := fun x => (hR_an x (mem_univ _)).differentiableAt
      have hr_deriv : deriv r 0 = deriv (kleinR (1 / 2) n₀ a) z₀ := by
        have hd := ((hR_diff (z₀ + 0)).hasDerivAt.comp 0 ((hasDerivAt_id' 0).const_add z₀)).sub_const (z₀ + (m : ℝ) * (2 * Real.pi))
        simpa [r, Function.comp_def, add_zero, mul_one] using hd.deriv
      have hR_deriv_sq : (deriv (kleinR (1 / 2) n₀ a) z₀) ^ 2 = deriv (kleinP (1 / 2) n₀ a) z₀ := by
        have hchain : HasDerivAt (fun x => kleinR (1 / 2) n₀ a (kleinR (1 / 2) n₀ a x))
            (deriv (kleinR (1 / 2) n₀ a) (kleinR (1 / 2) n₀ a z₀) * deriv (kleinR (1 / 2) n₀ a) z₀) z₀ :=
          (hR_diff _).hasDerivAt.comp z₀ (hR_diff z₀).hasDerivAt
        have hchainP : HasDerivAt (kleinP (1 / 2) n₀ a)
            (deriv (kleinR (1 / 2) n₀ a) (kleinR (1 / 2) n₀ a z₀) * deriv (kleinR (1 / 2) n₀ a) z₀) z₀ :=
          hchain.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => (hRR x).symm)
        have hshift_d : deriv (kleinR (1 / 2) n₀ a) (z₀ + (m : ℝ) * (2 * Real.pi)) =
            deriv (kleinR (1 / 2) n₀ a) z₀ := by
          have hd1 : HasDerivAt (fun x => kleinR (1 / 2) n₀ a (x + (m : ℝ) * (2 * Real.pi)))
              (deriv (kleinR (1 / 2) n₀ a) (z₀ + (m : ℝ) * (2 * Real.pi))) z₀ := by
            simpa [Function.comp_def, mul_one] using
              (hR_diff _).hasDerivAt.comp z₀ ((hasDerivAt_id' z₀).add_const ((m : ℝ) * (2 * Real.pi)))
          have hd2 : HasDerivAt (fun x => kleinR (1 / 2) n₀ a x - (m : ℝ) * (2 * Real.pi))
              (deriv (kleinR (1 / 2) n₀ a) z₀) z₀ :=
            (hR_diff z₀).hasDerivAt.sub_const _
          have heq : (fun x => kleinR (1 / 2) n₀ a (x + (m : ℝ) * (2 * Real.pi))) =
              fun x => kleinR (1 / 2) n₀ a x - (m : ℝ) * (2 * Real.pi) :=
            funext fun x => circle_antilift_add_int hR_per m x
          rw [heq] at hd1
          exact hd1.unique hd2
        rw [hm, hshift_d] at hchainP
        rw [sq, ← hchainP.deriv]
      have hderiv_r_ne0 : deriv r 0 ≠ 0 := by
        rw [hr_deriv]; intro h0
        have := hR_deriv_sq; rw [h0, zero_pow two_ne_zero] at this
        linarith [(hhyp_P z₀ hz₀.2).1]
      have hderiv_r_abs_ne1 : |deriv r 0| ≠ 1 := by
        rw [hr_deriv]; intro h1
        have hsq : (deriv (kleinR (1 / 2) n₀ a) z₀) ^ 2 = 1 := by
          rw [← sq_abs, h1, one_pow]
        rw [hR_deriv_sq] at hsq
        exact (hhyp_P z₀ hz₀.2).2 hsq
      -- Periodicity of `γK z₀` with half-period `sOfT z₀ π`:
      have hper_half : Function.Periodic (γK z₀) (sOfT z₀ Real.pi) := by
        have hsh : IsIntegralCurve XK (fun s => γK z₀ (s + sOfT z₀ Real.pi)) :=
          isIntegralCurve_shift (hγK_ic z₀) (sOfT z₀ Real.pi)
        have h0 : γK z₀ (0 + sOfT z₀ Real.pi) = γK z₀ 0 := by
          rw [zero_add]; dsimp only [γK]; rw [htOfS_left, htOfS_zero, hxOfT_zero]
          have hpi := hxOfT_pi_add z₀ 0
          simp only [Int.cast_zero, zero_mul, add_zero, zpow_zero, Equiv.Perm.coe_one, id_eq] at hpi
          rw [hpi, hm]
          exact (projK_eq_iff K eK _ _).mpr (Or.inr ⟨0, -m, by simp, by push_cast; ring⟩)
        intro s; exact congrFun (integralCurve_unique hsh (hγK_ic z₀) h0) s
      refine ⟨r, δ, ?_, hderiv_r_abs_ne1⟩
      refine ⟨hδ_pos, δ', hδ'_pos, min_le_left _ _, ?_, hr0, hderiv_r_ne0, j, σ,
        fun s => sOfT (z₀ + s) Real.pi, fun s => γK (z₀ + s),
        ?_, ?_, ?_, hdet_σ, (hsOfT_cont_param Real.pi ⟨le_of_lt Real.pi_pos, by linarith [Real.pi_pos]⟩).continuousOn,
        ?_, ?_, ?_, by simpa [add_zero] using hper_half, by simp [add_zero]⟩
      · intro s _
        exact ((hR_an (z₀ + s) (mem_univ _)).comp (analyticAt_const.add analyticAt_id)).sub analyticAt_const
      · intro y hy
        apply hδ1; rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
        exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hy.1, lt_of_lt_of_le hy.2 (min_le_left _ _)⟩
      · intro y _; exact analyticAt_fin2 analyticAt_const (analyticAt_const.add (analyticAt_const.mul analyticAt_id))
      · rw [hσ_0]; dsimp only [v₀]; rw [K.left_inv j hj]
        exact ⟨0, by dsimp only [γK]; rw [htOfS_zero, hxOfT_zero]⟩
      · intro s _
        have hs0 : sOfT (z₀ + s) 0 = 0 := by unfold sOfT kleinSOfT; simp
        rw [← hs0]; exact (hsOfT_bij (z₀ + s)).2.1 Real.pi_pos
      · intro s hs
        have h1 : dist (r s) (r 0) < δ := hδ2 (by
          rw [Real.dist_eq, sub_zero, abs_lt]
          exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩)
        rw [hr0, Real.dist_eq, sub_zero, abs_lt] at h1; exact h1
      · intro s hs
        have hs_mem : s ∈ Ioo (-δ) δ :=
          ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
        have hrs_mem : r s ∈ Ioo (-δ) δ := by
          have h1 : dist (r s) (r 0) < δ := hδ2 (by
            rw [Real.dist_eq, sub_zero, abs_lt]
            exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩)
          rw [hr0, Real.dist_eq, sub_zero, abs_lt] at h1; exact h1
        refine ⟨hγK_ic (z₀ + s), ?_, ?_, ?_⟩
        · rw [hinv_σ δ hδ_pos (min_le_left _ _) s hs_mem]; dsimp only [γK]; rw [htOfS_zero, hxOfT_zero]
        · rw [hinv_σ δ hδ_pos (min_le_left _ _) (r s) hrs_mem]
          dsimp only [γK]; rw [htOfS_left]
          have hpi := hxOfT_pi_add (z₀ + s) 0
          simp only [Int.cast_zero, zero_mul, add_zero, zpow_zero, Equiv.Perm.coe_one, id_eq] at hpi
          rw [hpi]
          exact (projK_eq_iff K eK _ _).mpr (Or.inr ⟨0, -m, by simp, by dsimp only [r]; push_cast; ring⟩)
        · intro u hu hmem
          rcases hmem with ⟨_, ⟨y, hy, rfl⟩, hy_eq⟩
          rw [hinv_σ δ hδ_pos (min_le_left _ _) y hy] at hy_eq
          dsimp only [γK] at hy_eq
          have ht_gt : 0 < tOfS (z₀ + s) u := by rw [← htOfS_zero (z₀ + s)]; exact htOfS_mono (z₀ + s) hu.1
          have ht_lt : tOfS (z₀ + s) u < Real.pi := by
            have := htOfS_mono (z₀ + s) hu.2; rw [htOfS_left] at this; exact this
          rcases (projK_eq_iff K eK _ _).mp hy_eq.symm with ⟨k₁, _, hk₁, _⟩ | ⟨k₁, _, hk₁, _⟩
          · dsimp only at hk₁; rw [zero_add] at hk₁; rw [hk₁] at ht_gt ht_lt
            have h1 : 0 < k₁ := by exact_mod_cast (show (0 : ℝ) < (k₁ : ℝ) by nlinarith only [Real.pi_pos, ht_gt])
            have h2 : k₁ < 1 := by exact_mod_cast (show (k₁ : ℝ) < 1 by nlinarith only [Real.pi_pos, ht_lt])
            omega
          · dsimp only at hk₁; rw [zero_add] at hk₁; rw [hk₁] at ht_gt ht_lt
            have h1 : (-1 : ℤ) < k₁ := by exact_mod_cast (show (-1 : ℝ) < (k₁ : ℝ) by nlinarith only [Real.pi_pos, ht_gt])
            have h2 : k₁ < 0 := by exact_mod_cast (show (k₁ : ℝ) < 0 by nlinarith only [Real.pi_pos, ht_lt])
            omega
    · -- Case B: `Rbar z₀ ≠ z₀` (2-cycle of `Rbar`, full return `P`):
      -- Distance mod `2π` between `z₀` and `Rbar z₀` is strictly positive:
      have hdist_pos : 0 < min (|Rbar z₀ - z₀|) (2 * Real.pi - |Rbar z₀ - z₀|) := by
        have hne : Rbar z₀ ≠ z₀ := hRfix
        have hlt2pi : |Rbar z₀ - z₀| < 2 * Real.pi := by
          have h1 := modTwoPi_mem (kleinR (1 / 2) n₀ a z₀)
          rw [abs_lt]; constructor <;> linarith [h1.1, h1.2, hz₀.1.1, hz₀.1.2]
        exact lt_min (abs_pos.mpr (sub_ne_zero.mpr hne)) (by linarith)
      set d0 : ℝ := min (|Rbar z₀ - z₀|) (2 * Real.pi - |Rbar z₀ - z₀|)
      set δ : ℝ := min (min δ₁ (Real.pi / 2)) (d0 / 4)
      have hδ_pos : 0 < δ := lt_min (lt_min hδ1_pos (by positivity)) (by positivity)
      let r : ℝ → ℝ := fun s => kleinP (1 / 2) n₀ a (z₀ + s) - z₀
      have hr0 : r 0 = 0 := by dsimp only [r]; rw [add_zero, hz₀.2, sub_self]
      have hr_cont : Continuous r := (hP_diff.continuous.comp (continuous_const.add continuous_id)).sub continuous_const
      obtain ⟨δ₂, hδ2_pos, hδ2⟩ := Metric.continuousAt_iff.mp hr_cont.continuousAt δ hδ_pos
      obtain ⟨δ₃, hδ3_pos, hδ3⟩ := Metric.continuousAt_iff.mp
        (hR_cont.comp (continuous_const.add continuous_id)).continuousAt (d0 / 4) (by positivity)
      set δ' : ℝ := min δ (min δ₂ δ₃)
      have hδ'_pos : 0 < δ' := lt_min hδ_pos (lt_min hδ2_pos hδ3_pos)
      have hr_deriv : deriv r 0 = deriv (kleinP (1 / 2) n₀ a) z₀ := by
        have hd := ((hP_diff (z₀ + 0)).hasDerivAt.comp 0 ((hasDerivAt_id' 0).const_add z₀)).sub_const z₀
        simpa [r, Function.comp_def, add_zero, mul_one] using hd.deriv
      refine ⟨r, δ, ?_, ?_⟩
      · refine ⟨hδ_pos, δ', hδ'_pos, min_le_left _ _, ?_, hr0, ?_, j, σ,
          fun s => sOfT (z₀ + s) (2 * Real.pi), fun s => γK (z₀ + s),
          ?_, ?_, ?_, hdet_σ, (hsOfT_cont_param (2 * Real.pi) ⟨by positivity, le_rfl⟩).continuousOn,
          ?_, ?_, ?_, by simpa [add_zero] using (hγK_periodic_of_fix hz₀.2).2.1, by simp [add_zero]⟩
        · intro s _
          exact ((hP_an (z₀ + s) (mem_univ _)).comp (analyticAt_const.add analyticAt_id)).sub analyticAt_const
        · rw [hr_deriv]; exact ne_of_gt (hhyp_P z₀ hz₀.2).1
        · intro y hy
          apply hδ1; rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
          have hle : δ ≤ δ₁ := le_trans (min_le_left _ _) (min_le_left _ _)
          exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
        · intro y _; exact analyticAt_fin2 analyticAt_const (analyticAt_const.add (analyticAt_const.mul analyticAt_id))
        · rw [hσ_0]; dsimp only [v₀]; rw [K.left_inv j hj]
          exact ⟨0, by dsimp only [γK]; rw [htOfS_zero, hxOfT_zero]⟩
        · intro s _
          have hs0 : sOfT (z₀ + s) 0 = 0 := by unfold sOfT kleinSOfT; simp
          rw [← hs0]; exact (hsOfT_bij (z₀ + s)).2.1 (by positivity)
        · intro s hs
          have h1 : dist (r s) (r 0) < δ := hδ2 (by
            rw [Real.dist_eq, sub_zero, abs_lt]
            have hle : δ' ≤ δ₂ := le_trans (min_le_right _ _) (min_le_left _ _)
            exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
          rw [hr0, Real.dist_eq, sub_zero, abs_lt] at h1; exact h1
        · intro s hs
          have hδ_le1 : δ ≤ δ₁ := le_trans (min_le_left _ _) (min_le_left _ _)
          have hs_mem : s ∈ Ioo (-δ) δ :=
            ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
          have hrs_mem : r s ∈ Ioo (-δ) δ := by
            have h1 : dist (r s) (r 0) < δ := hδ2 (by
              rw [Real.dist_eq, sub_zero, abs_lt]
              have hle : δ' ≤ δ₂ := le_trans (min_le_right _ _) (min_le_left _ _)
              exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
            rw [hr0, Real.dist_eq, sub_zero, abs_lt] at h1; exact h1
          refine ⟨hγK_ic (z₀ + s), ?_, ?_, ?_⟩
          · rw [hinv_σ δ hδ_pos hδ_le1 s hs_mem]; dsimp only [γK]; rw [htOfS_zero, hxOfT_zero]
          · rw [hinv_σ δ hδ_pos hδ_le1 (r s) hrs_mem]
            dsimp only [γK]; rw [htOfS_left]
            have h2pi := hxOfT_two_pi_mul (z₀ + s) 1
            simp only [Int.cast_one, one_mul, zpow_one, hPeq] at h2pi
            rw [h2pi]
            exact (projK_eq_iff K eK _ _).mpr (Or.inl ⟨1, 0, by simp, by dsimp only [r]; ring⟩)
          · intro u hu hmem
            rcases hmem with ⟨_, ⟨y, hy, rfl⟩, hy_eq⟩
            rw [hinv_σ δ hδ_pos hδ_le1 y hy] at hy_eq
            dsimp only [γK] at hy_eq
            have ht_gt : 0 < tOfS (z₀ + s) u := by rw [← htOfS_zero (z₀ + s)]; exact htOfS_mono (z₀ + s) hu.1
            have ht_lt : tOfS (z₀ + s) u < 2 * Real.pi := by
              have := htOfS_mono (z₀ + s) hu.2; rw [htOfS_left] at this; exact this
            rcases (projK_eq_iff K eK _ _).mp hy_eq.symm with ⟨k₁, _, hk₁, _⟩ | ⟨k₁, k₂, hk₁, hk₂⟩
            · dsimp only at hk₁; rw [zero_add] at hk₁; rw [hk₁] at ht_gt ht_lt
              have h1 : 0 < k₁ := by exact_mod_cast (show (0 : ℝ) < (k₁ : ℝ) by nlinarith [Real.pi_pos])
              have h2 : k₁ < 1 := by exact_mod_cast (show (k₁ : ℝ) < 1 by nlinarith [Real.pi_pos])
              omega
            · dsimp only at hk₁ hk₂; rw [zero_add] at hk₁
              have hk1_0 : k₁ = 0 := by
                rw [hk₁] at ht_gt ht_lt
                have h1 : (-1 : ℤ) < k₁ := by exact_mod_cast (show (-1 : ℝ) < (k₁ : ℝ) by nlinarith [Real.pi_pos])
                have h2 : k₁ < 1 := by exact_mod_cast (show (k₁ : ℝ) < 1 by nlinarith [Real.pi_pos])
                omega
              rw [hk1_0, Int.cast_zero, zero_mul, add_zero] at hk₁
              rw [hk₁] at hk₂
              have hpi := hxOfT_pi_add (z₀ + s) 0
              simp only [Int.cast_zero, zero_mul, add_zero, zpow_zero, Equiv.Perm.coe_one, id_eq] at hpi
              rw [hpi] at hk₂
              -- Now `R(z₀ + s) = z₀ + y - 2π k₂`, while `|R(z₀ + s) - R(z₀)| < d0 / 4` and `|y| < δ ≤ d0 / 4`:
              have hRclose : |kleinR (1 / 2) n₀ a (z₀ + s) - kleinR (1 / 2) n₀ a z₀| < d0 / 4 := by
                have hle : δ' ≤ δ₃ := le_trans (min_le_right _ _) (min_le_right _ _)
                have := hδ3 (x := s) (by
                  rw [Real.dist_eq, sub_zero, abs_lt]
                  exact ⟨by linarith [hs.1, hle], by linarith [hs.2, hle]⟩)
                simpa [Real.dist_eq, add_zero] using this
              have hy_abs : |y| < d0 / 4 := by
                have hle : δ ≤ d0 / 4 := min_le_right _ _
                rw [abs_lt]; exact ⟨by linarith [hy.1, hle], by linarith [hy.2, hle]⟩
              -- So `|(Rbar z₀ - z₀) + 2π * m'| < d0 / 2`, impossible since `d0 = min(|Rbar z₀ - z₀|, 2π - |Rbar z₀ - z₀|)`!
              set m' : ℤ := ⌊kleinR (1 / 2) n₀ a z₀ / (2 * Real.pi)⌋ + k₂
              have hdiff : |(Rbar z₀ - z₀) + (m' : ℝ) * (2 * Real.pi)| < d0 / 2 := by
                have heq : (Rbar z₀ - z₀) + (m' : ℝ) * (2 * Real.pi) =
                    (kleinR (1 / 2) n₀ a z₀ - kleinR (1 / 2) n₀ a (z₀ + s)) + y := by
                  unfold Rbar modTwoPi; dsimp only [m']; push_cast; linarith
                rw [heq]
                calc |(kleinR (1 / 2) n₀ a z₀ - kleinR (1 / 2) n₀ a (z₀ + s)) + y|
                    ≤ |kleinR (1 / 2) n₀ a z₀ - kleinR (1 / 2) n₀ a (z₀ + s)| + |y| := abs_add_le _ _
                  _ = |kleinR (1 / 2) n₀ a (z₀ + s) - kleinR (1 / 2) n₀ a z₀| + |y| := by rw [abs_sub_comm]
                  _ < d0 / 4 + d0 / 4 := add_lt_add hRclose hy_abs
                  _ = d0 / 2 := by ring
              have hd0_le1 : d0 ≤ |Rbar z₀ - z₀| := min_le_left _ _
              have hd0_le2 : d0 ≤ 2 * Real.pi - |Rbar z₀ - z₀| := min_le_right _ _
              have hdiff_lt : |(Rbar z₀ - z₀) + (m' : ℝ) * (2 * Real.pi)| < d0 := by linarith
              -- Case split on `m' = 0`, `m' ≥ 1`, `m' ≤ -1`:
              rcases lt_trichotomy m' 0 with hm_neg | hm0 | hm_pos
              · have hm_le : (m' : ℝ) ≤ -1 := by exact_mod_cast (show m' ≤ -1 by omega)
                have hbd : 2 * Real.pi - |Rbar z₀ - z₀| ≤ |(Rbar z₀ - z₀) + (m' : ℝ) * (2 * Real.pi)| := by
                  have h1 : (Rbar z₀ - z₀) + (m' : ℝ) * (2 * Real.pi) ≤ |Rbar z₀ - z₀| - 2 * Real.pi := by
                    nlinarith only [le_abs_self (Rbar z₀ - z₀), Real.pi_pos, hm_le]
                  have h2 := neg_le_abs ((Rbar z₀ - z₀) + (m' : ℝ) * (2 * Real.pi))
                  linarith
                linarith
              · rw [hm0] at hdiff_lt; simp at hdiff_lt; linarith
              · have hm_ge : (1 : ℝ) ≤ (m' : ℝ) := by exact_mod_cast (show 1 ≤ m' by omega)
                have hbd : 2 * Real.pi - |Rbar z₀ - z₀| ≤ |(Rbar z₀ - z₀) + (m' : ℝ) * (2 * Real.pi)| := by
                  have h1 : 2 * Real.pi - |Rbar z₀ - z₀| ≤ (Rbar z₀ - z₀) + (m' : ℝ) * (2 * Real.pi) := by
                    nlinarith only [neg_abs_le (Rbar z₀ - z₀), Real.pi_pos, hm_ge]
                  exact le_trans h1 (le_abs_self _)
                linarith
      · rw [hr_deriv, abs_of_pos (hhyp_P z₀ hz₀.2).1]
        exact (hhyp_P z₀ hz₀.2).2
  -- Exact separation characterization on `K`:
  -- `IsSeparatingPeriodicOrbit XK (Set.range (γK z₀)) ↔ Rbar z₀ ≠ z₀`!
  have hPhi_cont : ContinuousOn (fun p : ℝ × ℝ => projK K eK (p.1, xOfT p.2 p.1))
      (Icc (0 : ℝ) Real.pi ×ˢ Set.univ) := by
    have hZ_c : ContinuousOn (fun p : ℝ × ℝ => kleinZExt (1 / 2) n₀ a Pequiv p.2 p.1)
        (Icc (0 : ℝ) Real.pi ×ˢ Set.univ) :=
      (kleinZExt_continuous_joint_Icc0_2pi hc0 hc1 n₀ ha_pos hM1 hH_lip hcontr Pequiv hPeq).comp
        continuous_swap.continuousOn
        (fun p hp => by
          dsimp only [Prod.swap]
          exact ⟨mem_univ _, ⟨hp.1.1, by linarith [hp.1.2, Real.pi_pos]⟩⟩)
    have hθ_c : Continuous (fun p : ℝ × ℝ => kleinTheta (kleinRho n₀ a) p.1) :=
      (continuous_const.mul (Real.continuous_arctan.comp (Real.continuous_sin.div_const _))).comp continuous_fst
    have hX_c : ContinuousOn (fun p : ℝ × ℝ => xOfT p.2 p.1) (Icc (0 : ℝ) Real.pi ×ˢ Set.univ) :=
      hZ_c.add (continuous_const.mul hθ_c).continuousOn
    exact (projK_continuous K eK).comp_continuousOn (continuous_fst.continuousOn.prodMk hX_c)
  -- Every point `q ∈ K.carrier` is `projK (t, xOfT z t)` for some `t ∈ [0, π]` and `z ∈ [w, w + 2π)`:
  have hcover_strip : ∀ (w : ℝ) (q : K.carrier),
      ∃ t ∈ Icc (0 : ℝ) Real.pi, ∃ z ∈ Ico w (w + 2 * Real.pi), q = projK K eK (t, xOfT z t) := by
    intro w q
    obtain ⟨pT, hpT⟩ := Quotient.exists_rep (eK q)
    obtain ⟨t₁, ht₁⟩ := QuotientAddGroup.mk_surjective pT.1
    obtain ⟨x₁, hx₁⟩ := QuotientAddGroup.mk_surjective pT.2
    set t₂ : ℝ := modTwoPi t₁
    have ht2_mem := modTwoPi_mem t₁
    have ht2_eq : (t₂ : AddCircle (2 * Real.pi)) = (t₁ : AddCircle (2 * Real.pi)) :=
      (modTwoPi_eq_iff_addCircle _ _).mpr ⟨-⌊t₁ / (2 * Real.pi)⌋, by unfold t₂ modTwoPi; push_cast; ring⟩
    -- Move `t₂ ∈ [0, 2π)` into `[0, π]` using `J` if `t₂ > π`:
    have htx : ∃ t ∈ Icc (0 : ℝ) Real.pi, ∃ x : ℝ, q = projK K eK (t, x) := by
      by_cases hle : t₂ ≤ Real.pi
      · refine ⟨t₂, ⟨ht2_mem.1, hle⟩, x₁, ?_⟩
        unfold projK; rw [ht2_eq, ht₁, hx₁, Prod.mk.eta, hpT, eK.symm_apply_apply]
      · refine ⟨t₂ - Real.pi, ⟨by linarith, by linarith [ht2_mem.2]⟩, -x₁, ?_⟩
        have hq : q = projK K eK (t₂, x₁) := by
          unfold projK; rw [ht2_eq, ht₁, hx₁, Prod.mk.eta, hpT, eK.symm_apply_apply]
        rw [hq]
        exact (projK_eq_iff K eK _ _).mpr (Or.inr ⟨0, 0, by ring, by ring⟩)
    obtain ⟨t, ht, x, hq⟩ := htx
    obtain ⟨z₁, hz₁⟩ := hxOfT_surj t x
    set k : ℤ := ⌊(z₁ - w) / (2 * Real.pi)⌋
    set z : ℝ := z₁ - (k : ℝ) * (2 * Real.pi)
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hz_mem : z ∈ Ico w (w + 2 * Real.pi) := by
      constructor
      · have := (le_div_iff₀ h2pi).mp (Int.floor_le ((z₁ - w) / (2 * Real.pi)))
        dsimp only [z]; linarith
      · have := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one ((z₁ - w) / (2 * Real.pi)))
        dsimp only [z]; linarith
    refine ⟨t, ht, z, hz_mem, ?_⟩
    rw [hq, ← hz₁]
    have hx_shift : xOfT z₁ t = xOfT z t + (k : ℝ) * (2 * Real.pi) := by
      have hz1_eq : z₁ = z + (k : ℝ) * (2 * Real.pi) := by dsimp only [z]; ring
      rw [hz1_eq]
      exact circle_lift_add_int (f := fun u => xOfT u t) (fun u => hxOfT_add_two_pi u t) k z
    exact (projK_eq_iff K eK _ _).mpr (Or.inl ⟨0, k, by simp, hx_shift⟩)
  -- Helper: for `z₀ ∈ FixP`, `projK (t, xOfT z t) ∈ Set.range (γK z₀)` (with `t ∈ [0, π]`) iff
  -- `∃ k : ℤ, z = z₀ + 2π k ∨ z = kleinR z₀ + 2π k`:
  have hmem_orbit_iff : ∀ {z₀}, z₀ ∈ FixP → ∀ t ∈ Icc (0 : ℝ) Real.pi, ∀ z : ℝ,
      projK K eK (t, xOfT z t) ∈ Set.range (γK z₀) ↔
        (∃ k : ℤ, z = z₀ + (k : ℝ) * (2 * Real.pi)) ∨
        (∃ k : ℤ, z = kleinR (1 / 2) n₀ a z₀ + (k : ℝ) * (2 * Real.pi)) := by
    intro z₀ hz₀ t ht z
    constructor
    · rintro ⟨s, hs⟩
      dsimp only [γK] at hs
      rcases (projK_eq_iff K eK _ _).mp hs with ⟨k₁, k₂, hk₁, hk₂⟩ | ⟨k₁, k₂, hk₁, hk₂⟩
      · dsimp only at hk₁ hk₂; left
        have hx_t : xOfT z₀ (tOfS z₀ s) = xOfT z₀ t := by
          rw [hk₁]
          -- Since `P z₀ = z₀`, `xOfT z₀ (t + 2π k₁) = xOfT z₀ t`:
          unfold xOfT kleinXOfT
          rw [kleinTheta_add_int_two_pi]
          have hZ1 := kleinZExt_eq_on_Icc hc0 hc1 n₀ ha_pos hM1 hH_lip hcontr Pequiv hPeq z₀ k₁
            (t := t + (k₁ : ℝ) * (2 * Real.pi))
            ⟨by linarith [ht.1], by push_cast; linarith [ht.2, Real.pi_pos]⟩
          have hZ0 := kleinZExt_eq_on_Icc hc0 hc1 n₀ ha_pos hM1 hH_lip hcontr Pequiv hPeq z₀ 0
            (t := t)
            ⟨by simp [ht.1], by simp; linarith [ht.2, Real.pi_pos]⟩
          rw [hZ1, hZ0, hPequiv_fix hz₀.2 k₁, hPequiv_fix hz₀.2 0]
          simp only [add_sub_cancel_right, Int.cast_zero, zero_mul, sub_zero]
        rw [hx_t] at hk₂
        have hlift := circle_lift_add_int (f := fun u => xOfT u t) (fun u => hxOfT_add_two_pi u t) (-k₂) z₀
        have heq_x : xOfT (z₀ + ((-k₂ : ℤ) : ℝ) * (2 * Real.pi)) t = xOfT z t := by
          rw [hlift]; push_cast; linarith
        exact ⟨-k₂, ((hxOfT_mono t).injective heq_x).symm⟩
      · dsimp only at hk₁ hk₂; right
        have hx_t : xOfT z₀ (tOfS z₀ s) = -xOfT (kleinR (1 / 2) n₀ a z₀) t := by
          rw [hk₁]
          have hshift2pi : xOfT z₀ (t + Real.pi + (k₁ : ℝ) * (2 * Real.pi)) = xOfT z₀ (t + Real.pi) := by
            unfold xOfT kleinXOfT
            rw [kleinTheta_add_int_two_pi]
            have hZ1 := kleinZExt_eq_on_Icc hc0 hc1 n₀ ha_pos hM1 hH_lip hcontr Pequiv hPeq z₀ k₁
              (t := t + Real.pi + (k₁ : ℝ) * (2 * Real.pi))
              ⟨by linarith [ht.1, Real.pi_pos], by push_cast; linarith [ht.2, Real.pi_pos]⟩
            have hZ0 := kleinZExt_eq_on_Icc hc0 hc1 n₀ ha_pos hM1 hH_lip hcontr Pequiv hPeq z₀ 0
              (t := t + Real.pi)
              ⟨by simp; linarith [ht.1, Real.pi_pos], by simp; linarith [ht.2, Real.pi_pos]⟩
            rw [hZ1, hZ0, hPequiv_fix hz₀.2 k₁, hPequiv_fix hz₀.2 0]
            simp only [add_sub_cancel_right, Int.cast_zero, zero_mul, sub_zero]
          rw [hshift2pi]
          exact kleinXOfT_shift_pi hc0 hc1 n₀ ha_pos hM1 hH_lip hcontr Pequiv hPeq z₀ ht
        rw [hx_t] at hk₂
        have hlift := circle_lift_add_int (f := fun u => xOfT u t) (fun u => hxOfT_add_two_pi u t) k₂ (kleinR (1 / 2) n₀ a z₀)
        have heq_x : xOfT (kleinR (1 / 2) n₀ a z₀ + (k₂ : ℝ) * (2 * Real.pi)) t = xOfT z t := by
          rw [hlift]; linarith
        exact ⟨k₂, ((hxOfT_mono t).injective heq_x).symm⟩
    · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
      · refine ⟨sOfT z₀ t, ?_⟩
        dsimp only [γK]; rw [htOfS_left]
        have hlift := circle_lift_add_int (f := fun u => xOfT u t) (fun u => hxOfT_add_two_pi u t) k z₀
        exact (projK_eq_iff K eK _ _).mpr (Or.inl ⟨0, -k, by simp, by rw [hlift]; push_cast; ring⟩)
      · refine ⟨sOfT z₀ (t + Real.pi), ?_⟩
        dsimp only [γK]; rw [htOfS_left]
        have hsh_pi : xOfT z₀ (t + Real.pi) = -xOfT (kleinR (1 / 2) n₀ a z₀) t :=
          kleinXOfT_shift_pi hc0 hc1 n₀ ha_pos hM1 hH_lip hcontr Pequiv hPeq z₀ ht
        rw [hsh_pi]
        have hlift := circle_lift_add_int (f := fun u => xOfT u t) (fun u => hxOfT_add_two_pi u t) k (kleinR (1 / 2) n₀ a z₀)
        exact (projK_eq_iff K eK _ _).mpr (Or.inr ⟨0, k, by simp, by rw [hlift]; ring⟩)
  -- Non-separating when `Rbar z₀ = z₀`:
  have hnonsep : ∀ z₀ ∈ FixP, Rbar z₀ = z₀ → IsPreconnected (Set.range (γK z₀))ᶜ := by
    intro z₀ hz₀ hRfix
    obtain ⟨m, hm⟩ := (modTwoPi_eq_iff _ _).mp (by rw [modTwoPi_eq_self hz₀.1]; exact hRfix : modTwoPi (kleinR (1 / 2) n₀ a z₀) = modTwoPi z₀)
    have hcompl_eq : (Set.range (γK z₀))ᶜ =
        (fun p : ℝ × ℝ => projK K eK (p.1, xOfT p.2 p.1)) ''
          (Icc (0 : ℝ) Real.pi ×ˢ Ioo z₀ (z₀ + 2 * Real.pi)) := by
      ext q
      simp only [mem_compl_iff, mem_image, mem_prod]
      constructor
      · intro hq
        obtain ⟨t, ht, z, hz, rfl⟩ := hcover_strip z₀ q
        have hne : z ≠ z₀ := by
          intro hzz; subst hzz; apply hq
          exact (hmem_orbit_iff hz₀ t ht z).mpr (Or.inl ⟨0, by simp⟩)
        exact ⟨(t, z), ⟨ht, lt_of_le_of_ne hz.1 hne.symm, hz.2⟩, rfl⟩
      · rintro ⟨⟨t, z⟩, ⟨ht, hz1, hz2⟩, rfl⟩ hmem
        rcases (hmem_orbit_iff hz₀ t ht z).mp hmem with ⟨k, hk⟩ | ⟨k, hk⟩
        · have hk1 : 0 < k := by exact_mod_cast (show (0 : ℝ) < (k : ℝ) by nlinarith [Real.pi_pos])
          have hk2 : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by nlinarith [Real.pi_pos])
          omega
        · rw [hm] at hk
          have h1 : 0 < m + k := by
            have : (0 : ℝ) < ((m + k : ℤ) : ℝ) := by push_cast; nlinarith [Real.pi_pos]
            exact_mod_cast this
          have h2 : m + k < 1 := by
            have : ((m + k : ℤ) : ℝ) < 1 := by push_cast; nlinarith [Real.pi_pos]
            exact_mod_cast this
          omega
    rw [hcompl_eq]
    have hrect_conn : IsPreconnected (Icc (0 : ℝ) Real.pi ×ˢ Ioo z₀ (z₀ + 2 * Real.pi)) :=
      (isPreconnected_Icc).prod (isPreconnected_Ioo)
    exact hrect_conn.image _ (hPhi_cont.mono (prod_mono subset_rfl (subset_univ _)))
  -- Separating when `Rbar z₀ ≠ z₀`:
  have hsep : ∀ z₀ ∈ FixP, Rbar z₀ ≠ z₀ → ¬ IsPreconnected (Set.range (γK z₀))ᶜ := by
    intro z₀ hz₀ hRne
    have hz0F : z₀ ∈ FixPFin := (Set.Finite.mem_toFinset hFixP_fin).mpr hz₀
    -- WLOG order `{z₀, Rbar z₀}` as `z₁ < z₂`:
    have hordered : ∃ z₁ z₂ : ℝ, z₁ ∈ FixP ∧ z₂ ∈ FixP ∧ z₁ < z₂ ∧ Rbar z₁ = z₂ ∧ Rbar z₂ = z₁ ∧
        Set.range (γK z₁) = Set.range (γK z₀) := by
      have hRz0_mem : Rbar z₀ ∈ FixP := (Set.Finite.mem_toFinset hFixP_fin).mp (hRbar_maps z₀ hz0F)
      rcases lt_or_gt_of_ne hRne with hlt | hgt
      · refine ⟨Rbar z₀, z₀, hRz0_mem, hz₀, hlt, hRbar_inv z₀ hz0F, rfl, ?_⟩
        exact (hγK_range_eq_iff _ hRz0_mem _ hz₀).mpr (by rw [hRbar_inv z₀ hz0F, Finset.pair_comm])
      · exact ⟨z₀, Rbar z₀, hz₀, hRz0_mem, hgt, rfl, hRbar_inv z₀ hz0F, rfl⟩
    obtain ⟨z₁, z₂, hz₁, hz₂, hz1_lt_z2, hRz1, hRz2, hO_eq⟩ := hordered
    rw [← hO_eq]
    have hz2_lt : z₂ < z₁ + 2 * Real.pi := by linarith [hz₁.1.1, hz₂.1.2]
    -- Find `m : ℤ` with `R z₁ = z₂ + 2π m` and `R z₂ = z₁ + 2π m`:
    obtain ⟨m, hm1⟩ : ∃ m : ℤ, kleinR (1 / 2) n₀ a z₁ = z₂ + (m : ℝ) * (2 * Real.pi) := by
      have := (modTwoPi_eq_iff (kleinR (1 / 2) n₀ a z₁) z₂).mp (by rw [modTwoPi_eq_self hz₂.1]; exact hRz1)
      exact this
    have hm2 : kleinR (1 / 2) n₀ a z₂ = z₁ + (m : ℝ) * (2 * Real.pi) := by
      have h1 : kleinR (1 / 2) n₀ a (kleinR (1 / 2) n₀ a z₁) = z₁ := by rw [hRR, hz₁.2]
      rw [hm1, circle_antilift_add_int hR_per] at h1
      linarith
    -- Define the two closed halves `C₁, C₂` covering `K` and meeting ONLY along `O = Set.range (γK z₁)`:
    let Φ : ℝ × ℝ → K.carrier := fun p => projK K eK (p.1, xOfT p.2 p.1)
    let C₁ : Set K.carrier := Φ '' (Icc (0 : ℝ) Real.pi ×ˢ Icc z₁ z₂)
    let C₂ : Set K.carrier := Φ '' (Icc (0 : ℝ) Real.pi ×ˢ Icc z₂ (z₁ + 2 * Real.pi))
    have hC1_closed : IsClosed C₁ :=
      ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
        (hPhi_cont.mono (prod_mono subset_rfl (subset_univ _)))).isClosed
    have hC2_closed : IsClosed C₂ :=
      ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
        (hPhi_cont.mono (prod_mono subset_rfl (subset_univ _)))).isClosed
    -- Disjointness of `C₁ \ O` and `C₂ \ O` (equivalently `C₁ ∩ C₂ ⊆ O`):
    have hC1_inter_C2 : C₁ ∩ C₂ ⊆ Set.range (γK z₁) := by
      rintro q ⟨⟨⟨t, z⟩, ⟨ht, hz1_le, hz2_le⟩, rfl⟩, ⟨⟨t', z'⟩, ⟨ht', hz'1_le, hz'2_le⟩, hqq⟩⟩
      by_cases hbd1 : z = z₁ ∨ z = z₂
      · rcases hbd1 with h1 | h2
        · rw [h1]; exact (hmem_orbit_iff hz₁ t ht z₁).mpr (Or.inl ⟨0, by simp⟩)
        · rw [h2]; exact (hmem_orbit_iff hz₁ t ht z₂).mpr (Or.inr ⟨-m, by rw [hm1]; push_cast; ring⟩)
      by_cases hbd2 : z' = z₂ ∨ z' = z₁ + 2 * Real.pi
      · rw [← hqq]
        rcases hbd2 with h1 | h2
        · rw [h1]; exact (hmem_orbit_iff hz₁ t' ht' z₂).mpr (Or.inr ⟨-m, by rw [hm1]; push_cast; ring⟩)
        · rw [h2]; exact (hmem_orbit_iff hz₁ t' ht' _).mpr (Or.inl ⟨1, by simp⟩)
      exfalso
      push Not at hbd1 hbd2
      have hz_oo : z₁ < z ∧ z < z₂ := ⟨lt_of_le_of_ne hz1_le hbd1.1.symm, lt_of_le_of_ne hz2_le hbd1.2⟩
      have hz'_oo : z₂ < z' ∧ z' < z₁ + 2 * Real.pi :=
        ⟨lt_of_le_of_ne hz'1_le hbd2.1.symm, lt_of_le_of_ne hz'2_le hbd2.2⟩
      rcases (projK_eq_iff K eK _ _).mp hqq with ⟨k₁, k₂, hk₁, hk₂⟩ | ⟨k₁, k₂, hk₁, hk₂⟩
      · dsimp only at hk₁ hk₂
        have hk1_0 : k₁ = 0 := by
          have h1 : (-1 : ℤ) < k₁ := by exact_mod_cast (show (-1 : ℝ) < (k₁ : ℝ) by nlinarith only [ht.1, ht.2, ht'.1, ht'.2, hk₁, Real.pi_pos])
          have h2 : k₁ < 1 := by exact_mod_cast (show (k₁ : ℝ) < 1 by nlinarith only [ht.1, ht.2, ht'.1, ht'.2, hk₁, Real.pi_pos])
          omega
        rw [hk1_0, Int.cast_zero, zero_mul, add_zero] at hk₁
        rw [hk₁] at hk₂
        have hlift := circle_lift_add_int (f := fun u => xOfT u t) (fun u => hxOfT_add_two_pi u t) k₂ z
        have heq_x : xOfT z' t = xOfT (z + (k₂ : ℝ) * (2 * Real.pi)) t := by rw [hlift]; exact hk₂
        have hz_eq := (hxOfT_mono t).injective heq_x
        have hk2_lt : k₂ < 1 := by exact_mod_cast (show (k₂ : ℝ) < 1 by nlinarith only [hz_eq, hz_oo.1, hz'_oo.2, Real.pi_pos])
        have hk2_gt : 0 < k₂ := by exact_mod_cast (show (0 : ℝ) < (k₂ : ℝ) by nlinarith only [hz_eq, hz_oo.2, hz'_oo.1, Real.pi_pos])
        omega
      · dsimp only at hk₁ hk₂ -- Either `(t', t) = (π, 0)` (with `k₁ = 0`) or `(t', t) = (0, π)` (with `k₁ = -1`):
        have hcases : (t' = Real.pi ∧ t = 0) ∨ (t' = 0 ∧ t = Real.pi) := by
          have hk1_lo : (-1 : ℤ) ≤ k₁ := by
            have : (-2 : ℝ) < (k₁ : ℝ) := by nlinarith only [ht.1, ht.2, ht'.1, ht'.2, hk₁, Real.pi_pos]
            have : (-2 : ℤ) < k₁ := by exact_mod_cast this
            omega
          have hk1_hi : k₁ ≤ 0 := by
            have : (k₁ : ℝ) < 1 := by nlinarith only [ht.1, ht.2, ht'.1, ht'.2, hk₁, Real.pi_pos]
            have : k₁ < 1 := by exact_mod_cast this
            omega
          have h01 : k₁ = 0 ∨ k₁ = -1 := by omega
          rcases h01 with rfl | rfl
          · left; simp at hk₁; constructor <;> linarith [ht.1, ht.2, ht'.1, ht'.2]
          · right; push_cast at hk₁; constructor <;> linarith [ht.1, ht.2, ht'.1, ht'.2]
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hpi := hxOfT_pi_add z' 0
          simp only [Int.cast_zero, zero_mul, add_zero, zpow_zero, Equiv.Perm.coe_one, id_eq] at hpi
          rw [hpi, hxOfT_zero] at hk₂
          -- `R z' = z - 2π k₂`, while `R z' ∈ (z₂ + 2π(m-1), z₁ + 2π m)`:
          have hRz'_lt : kleinR (1 / 2) n₀ a z' < z₁ + (m : ℝ) * (2 * Real.pi) := by
            rw [← hm2]; exact hR_anti hz'_oo.1
          have hRz'_gt : z₂ + ((m : ℝ) - 1) * (2 * Real.pi) < kleinR (1 / 2) n₀ a z' := by
            have h1 := hR_anti hz'_oo.2
            rw [hR_per, hm1] at h1
            linarith
          have h1 : m - 1 < -k₂ := by
            have : ((m - 1 : ℤ) : ℝ) < ((-k₂ : ℤ) : ℝ) := by
              push_cast; nlinarith only [Real.pi_pos, hRz'_gt, hk₂, hz_oo.2]
            exact_mod_cast this
          have h2 : -k₂ < m := by
            have : ((-k₂ : ℤ) : ℝ) < (m : ℝ) := by
              push_cast; nlinarith only [Real.pi_pos, hRz'_lt, hk₂, hz_oo.1]
            exact_mod_cast this
          omega
        · have hpi := hxOfT_pi_add z 0
          simp only [Int.cast_zero, zero_mul, add_zero, zpow_zero, Equiv.Perm.coe_one, id_eq] at hpi
          rw [hpi, hxOfT_zero] at hk₂
          -- `z' = R z + 2π k₂`, while `R z ∈ (z₁ + 2π m, z₂ + 2π m)`:
          have hRz_gt : z₁ + (m : ℝ) * (2 * Real.pi) < kleinR (1 / 2) n₀ a z := by
            rw [← hm2]; exact hR_anti hz_oo.2
          have hRz_lt : kleinR (1 / 2) n₀ a z < z₂ + (m : ℝ) * (2 * Real.pi) := by
            rw [← hm1]; exact hR_anti hz_oo.1
          have h1 : 0 < m + k₂ := by
            have : (0 : ℝ) < ((m + k₂ : ℤ) : ℝ) := by
              push_cast; nlinarith only [Real.pi_pos, hRz_lt, hk₂, hz'_oo.1]
            exact_mod_cast this
          have h2 : m + k₂ < 1 := by
            have : ((m + k₂ : ℤ) : ℝ) < 1 := by
              push_cast; nlinarith only [Real.pi_pos, hRz_gt, hk₂, hz'_oo.2]
            exact_mod_cast this
          omega
    -- `C₁ ∪ C₂ = Set.univ`:
    have hC_cover : C₁ ∪ C₂ = Set.univ := by
      ext q; simp only [mem_union, mem_univ, iff_true]
      obtain ⟨t, ht, z, hz, rfl⟩ := hcover_strip z₁ q
      rcases le_total z z₂ with hle | hge
      · left; exact ⟨(t, z), ⟨ht, hz.1, hle⟩, rfl⟩
      · right; exact ⟨(t, z), ⟨ht, hge, le_of_lt hz.2⟩, rfl⟩
    -- Open separating pair `U₁ := C₂ᶜ`, `U₂ := C₁ᶜ`!
    intro hconn
    have hsub : (Set.range (γK z₁))ᶜ ⊆ C₂ᶜ ∪ C₁ᶜ := by
      intro q hq
      by_contra hnot
      simp only [mem_union, mem_compl_iff, not_or, not_not] at hnot
      exact hq (hC1_inter_C2 ⟨hnot.2, hnot.1⟩)
    have hne1 : ((Set.range (γK z₁))ᶜ ∩ C₂ᶜ).Nonempty := by
      let zm : ℝ := (z₁ + z₂) / 2
      have hzm_def : zm = (z₁ + z₂) / 2 := rfl
      have hzm_mem : Φ (0, zm) ∈ C₁ := ⟨(0, zm), ⟨⟨le_rfl, le_of_lt Real.pi_pos⟩, by linarith [hzm_def, hz1_lt_z2], by linarith [hzm_def, hz1_lt_z2]⟩, rfl⟩
      have hzm_notO : Φ (0, zm) ∉ Set.range (γK z₁) := by
        intro hmem
        rcases (hmem_orbit_iff hz₁ 0 ⟨le_rfl, le_of_lt Real.pi_pos⟩ zm).mp hmem with ⟨k, hk⟩ | ⟨k, hk⟩
        · have h1 : 0 < k := by exact_mod_cast (show (0 : ℝ) < (k : ℝ) by nlinarith only [Real.pi_pos, hk, hzm_def, hz1_lt_z2])
          have h2 : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by nlinarith only [Real.pi_pos, hk, hzm_def, hz1_lt_z2, hz2_lt])
          omega
        · rw [hm1] at hk
          have h1 : (-1 : ℤ) < m + k := by
            have : (-1 : ℝ) < ((m + k : ℤ) : ℝ) := by push_cast; nlinarith only [Real.pi_pos, hk, hzm_def, hz1_lt_z2, hz2_lt]
            exact_mod_cast this
          have h2 : m + k < 0 := by
            have : ((m + k : ℤ) : ℝ) < 0 := by push_cast; nlinarith only [Real.pi_pos, hk, hzm_def, hz1_lt_z2]
            exact_mod_cast this
          omega
      exact ⟨Φ (0, zm), hzm_notO, fun hC2 => hzm_notO (hC1_inter_C2 ⟨hzm_mem, hC2⟩)⟩
    have hne2 : ((Set.range (γK z₁))ᶜ ∩ C₁ᶜ).Nonempty := by
      let zm : ℝ := (z₂ + (z₁ + 2 * Real.pi)) / 2
      have hzm_def : zm = (z₂ + (z₁ + 2 * Real.pi)) / 2 := rfl
      have hzm_mem : Φ (0, zm) ∈ C₂ := ⟨(0, zm), ⟨⟨le_rfl, le_of_lt Real.pi_pos⟩, by linarith [hzm_def, hz2_lt], by linarith [hzm_def, hz2_lt]⟩, rfl⟩
      have hzm_notO : Φ (0, zm) ∉ Set.range (γK z₁) := by
        intro hmem
        rcases (hmem_orbit_iff hz₁ 0 ⟨le_rfl, le_of_lt Real.pi_pos⟩ zm).mp hmem with ⟨k, hk⟩ | ⟨k, hk⟩
        · have h1 : 0 < k := by exact_mod_cast (show (0 : ℝ) < (k : ℝ) by nlinarith only [Real.pi_pos, hk, hzm_def, hz1_lt_z2, hz2_lt])
          have h2 : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by nlinarith only [Real.pi_pos, hk, hzm_def, hz2_lt])
          omega
        · rw [hm1] at hk
          have h1 : 0 < m + k := by
            have : (0 : ℝ) < ((m + k : ℤ) : ℝ) := by push_cast; nlinarith only [Real.pi_pos, hk, hzm_def, hz2_lt]
            exact_mod_cast this
          have h2 : m + k < 1 := by
            have : ((m + k : ℤ) : ℝ) < 1 := by push_cast; nlinarith only [Real.pi_pos, hk, hzm_def, hz1_lt_z2, hz2_lt]
            exact_mod_cast this
          omega
      exact ⟨Φ (0, zm), hzm_notO, fun hC1 => hzm_notO (hC1_inter_C2 ⟨hC1, hzm_mem⟩)⟩
    obtain ⟨q, _, hq2, hq1⟩ := hconn C₂ᶜ C₁ᶜ hC2_closed.isOpen_compl hC1_closed.isOpen_compl hsub hne1 hne2
    have hqU : q ∈ C₁ ∪ C₂ := by rw [hC_cover]; exact mem_univ q
    rcases hqU with h1 | h2
    · exact hq1 h1
    · exact hq2 h2
  -- Exact count of separating periodic orbits on `K` is `n - 1`:
  have hXK_sep_card : {O : Set K.carrier | IsSeparatingPeriodicOrbit XK O}.encard = (n - 1 : ℕ∞) := by
    let S2 : Finset ℝ := FixPFin.filter (fun z => Rbar z ≠ z)
    let O2 : Finset (Finset ℝ) := S2.image (fun z => ({z, Rbar z} : Finset ℝ))
    let f : Finset ℝ → Set K.carrier := fun C =>
      if h : ∃ z ∈ FixP, ({z, Rbar z} : Finset ℝ) = C then Set.range (γK (Classical.choose h)) else ∅
    have hf_img : f '' (O2 : Set (Finset ℝ)) = {O : Set K.carrier | IsSeparatingPeriodicOrbit XK O} := by
      ext O; simp only [mem_image, Finset.mem_coe, O2, S2, Finset.mem_image, Finset.mem_filter,
        mem_setOf_eq]
      constructor
      · rintro ⟨C, ⟨z, ⟨hz, hzne⟩, rfl⟩, rfl⟩
        have hz' : z ∈ FixP := (Set.Finite.mem_toFinset hFixP_fin).mp hz
        have hex : ∃ w ∈ FixP, ({w, Rbar w} : Finset ℝ) = {z, Rbar z} := ⟨z, hz', rfl⟩
        dsimp only [f]; rw [dif_pos hex]
        have hO_eq := (hγK_range_eq_iff _ (Classical.choose_spec hex).1 z hz').mpr (Classical.choose_spec hex).2
        rw [hO_eq]
        exact ⟨(hγK_periodic_of_fix hz'.2).2.2, hsep z hz' hzne⟩
      · rintro ⟨hO_per, hO_nconn⟩
        have hO' : O ∈ (fun z => Set.range (γK z)) '' FixP := by rw [← hXK_orbits_eq]; exact hO_per
        obtain ⟨z, hz, rfl⟩ := hO'
        have hzF : z ∈ FixPFin := (Set.Finite.mem_toFinset hFixP_fin).mpr hz
        have hzne : Rbar z ≠ z := fun heq => hO_nconn (hnonsep z hz heq)
        refine ⟨{z, Rbar z}, ⟨z, ⟨hzF, hzne⟩, rfl⟩, ?_⟩
        have hex : ∃ w ∈ FixP, ({w, Rbar w} : Finset ℝ) = {z, Rbar z} := ⟨z, hz, rfl⟩
        dsimp only [f]; rw [dif_pos hex]
        exact (hγK_range_eq_iff _ (Classical.choose_spec hex).1 z hz).mpr (Classical.choose_spec hex).2
    have hf_inj : Set.InjOn f (O2 : Set (Finset ℝ)) := by
      intro C₁ hC₁ C₂ hC₂ hfeq
      obtain ⟨z₁, hz₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hC₁)
      obtain ⟨z₂, hz₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hC₂)
      have hz1' : z₁ ∈ FixP := (Set.Finite.mem_toFinset hFixP_fin).mp (Finset.mem_filter.mp hz₁).1
      have hz2' : z₂ ∈ FixP := (Set.Finite.mem_toFinset hFixP_fin).mp (Finset.mem_filter.mp hz₂).1
      have hex1 : ∃ w ∈ FixP, ({w, Rbar w} : Finset ℝ) = {z₁, Rbar z₁} := ⟨z₁, hz1', rfl⟩
      have hex2 : ∃ w ∈ FixP, ({w, Rbar w} : Finset ℝ) = {z₂, Rbar z₂} := ⟨z₂, hz2', rfl⟩
      dsimp only [f] at hfeq
      rw [dif_pos hex1, dif_pos hex2] at hfeq
      have heq := (hγK_range_eq_iff _ (Classical.choose_spec hex1).1 _ (Classical.choose_spec hex2).1).mp hfeq
      rw [(Classical.choose_spec hex1).2, (Classical.choose_spec hex2).2] at heq
      exact heq
    rw [← hf_img, hf_inj.encard_image, Set.encard_coe_eq_coe_finsetCard, hO2_card]
    rw [ENat.coe_sub]; simp
  exact ⟨p, hXT_ns, hXT_card, hXT_hyp, hXK_ns, hXK_card, hXK_hyp, hXK_sep_card⟩

end ExactCount

/-! ## 6. Exported Section 2.1 Theorems -/

/-- **Section 2.1 (Exact Klein bottle realization — unconditional):**
Proves `theorem_sec2_klein_bottle_exact_count` directly from `klein_exact_realization_both`. -/
theorem theorem_sec2_klein_bottle_exact_count_proof
    (T2 K : RealAnalyticSurface)
    (hK : IsStandardKleinBottle T2 K) :
    ∃ F : AnalyticVectorFieldFamily T2.toRealAnalyticManifold K,
      ∀ n : ℕ, 1 ≤ n →
        ∃ p : T2.carrier,
          IsNonsingular (F.eval p) ∧
          {O : Set K.carrier | IsPeriodicOrbit (F.eval p) O}.encard = (n + 1 : ℕ∞) ∧
          (∀ O : Set K.carrier,
            IsPeriodicOrbit (F.eval p) O → IsHyperbolicPeriodicOrbit (F.eval p) O) ∧
          {O : Set K.carrier | IsSeparatingPeriodicOrbit (F.eval p) O}.encard =
            (n - 1 : ℕ∞) := by
  obtain ⟨_, eT, eK, heT, heK⟩ := hK
  refine ⟨kleinBottleFamily T2 K heT heK, fun n hn => ?_⟩
  obtain ⟨p, _, _, _, hXK_ns, hXK_card, hXK_hyp, hXK_sep⟩ :=
    klein_exact_realization_both T2 K eT heT eK heK n hn
  exact ⟨p, hXK_ns, hXK_card, hXK_hyp, hXK_sep⟩

/-- **Unbounded hyperbolic periodic orbits on the standard 2-torus `T²`:**
Proves that `T²` admits a compact two-parameter real analytic family (over `T²`) realizing
exact `2n` hyperbolic periodic orbits for every `n ≥ 1`, hence arbitrarily many. -/
theorem torus_unbounded_hyperbolic_family
    (T2 K : RealAnalyticSurface)
    (hK : IsStandardKleinBottle T2 K) :
    ∃ F : AnalyticVectorFieldFamily T2.toRealAnalyticManifold T2,
      ∀ N : ℕ, ∃ p : T2.carrier,
        (N : ℕ∞) ≤ {O : Set T2.carrier | IsHyperbolicPeriodicOrbit (F.eval p) O}.encard := by
  obtain ⟨_, eT, eK, heT, heK⟩ := hK
  refine ⟨kleinTorusFamily T2 heT, fun N => ?_⟩
  obtain ⟨p, _, hXT_card, hXT_hyp, _, _, _, _⟩ :=
    klein_exact_realization_both T2 K eT heT eK heK (N + 1) (Nat.succ_pos N)
  refine ⟨p, ?_⟩
  have hsub : {O : Set T2.carrier | IsPeriodicOrbit ((kleinTorusFamily T2 heT).eval p) O} ⊆
      {O : Set T2.carrier | IsHyperbolicPeriodicOrbit ((kleinTorusFamily T2 heT).eval p) O} :=
    fun O hO => hXT_hyp O hO
  calc (N : ℕ∞) ≤ (2 * (N + 1) : ℕ∞) := by exact_mod_cast (show N ≤ 2 * (N + 1) by omega)
    _ = {O : Set T2.carrier | IsPeriodicOrbit ((kleinTorusFamily T2 heT).eval p) O}.encard :=
        hXT_card.symm
    _ ≤ {O : Set T2.carrier | IsHyperbolicPeriodicOrbit ((kleinTorusFamily T2 heT).eval p) O}.encard :=
        Set.encard_le_encard hsub

end SurfaceCycles
