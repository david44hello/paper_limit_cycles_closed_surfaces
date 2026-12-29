-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SurfaceCycles.Proofs.Sec2KleinODE

/-!
# Real analyticity of the Klein bottle return maps `kleinQ`, `kleinR`, and `kleinP`

Using the holomorphic extension `kleinFC` (already entire on `ℂ`) and the Poisson kernel
`kleinKC c z = (1 + c² - 2 c cos z)⁻¹` on a horizontal strip `{z : ℂ | |z.im| ≤ δ}`, we
extend the Picard contraction of `Sec2KleinODE` to `C(KleinDom, ℂ)`, prove complex
differentiability `DifferentiableOn ℂ` of `z₀ ↦ kleinSolC z₀ t` on the open strip
`{|z₀.im| < δ / 2}` via the linear variational contraction, and deduce via Cauchy's theorem
(`DifferentiableOn.analyticOnNhd`) that `kleinQ c n₀ a`, `kleinR c n₀ a`, and `kleinP c n₀ a`
are globally real analytic (`AnalyticOnNhd ℝ ... Set.univ`) for all sufficiently small `a > 0`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff Classical

namespace SurfaceCycles

/-! ## 1. Holomorphic extensions `kleinFC`, `kleinKC`, `kleinHC` on a horizontal strip -/

/-- Complex Poisson kernel `K_c(z) = (1 + c² - 2 c cos z)⁻¹`. -/
noncomputable def kleinKC (c : ℝ) (z : ℂ) : ℂ :=
  (1 + (c : ℂ) ^ 2 - 2 * (c : ℂ) * Complex.cos z)⁻¹

lemma kleinFC_real (x : ℝ) : kleinFC (x : ℂ) = (kleinF x : ℂ) := by
  unfold kleinFC kleinF
  rw [Complex.ofReal_tsum]
  congr 1; funext j
  rw [Complex.ofReal_mul, Complex.ofReal_sin, Complex.ofReal_mul, Complex.ofReal_natCast]

lemma kleinKC_real (c x : ℝ) : kleinKC c (x : ℂ) = (kleinK c x : ℂ) := by
  unfold kleinKC kleinK
  push_cast; rfl

lemma kleinFC_periodic (z : ℂ) : kleinFC (z + (2 * Real.pi : ℝ)) = kleinFC z := by
  unfold kleinFC
  congr 1; funext j
  have h : (kleinM j : ℂ) * (z + (2 * Real.pi : ℝ)) =
      (kleinM j : ℂ) * z + (kleinM j : ℕ) * (2 * Real.pi) := by push_cast; ring
  rw [h, Complex.sin_add_nat_mul_two_pi]

lemma kleinKC_periodic (c : ℝ) (z : ℂ) : kleinKC c (z + (2 * Real.pi : ℝ)) = kleinKC c z := by
  unfold kleinKC
  push_cast
  rw [Complex.cos_add_two_pi]

lemma kleinFC_differentiable : Differentiable ℂ kleinFC := by
  -- Extract directly via the exact same entire-series argument as `kleinF_analytic`:
  intro z₀
  set R := ‖z₀‖ + 1
  have hR : 0 < R := by positivity
  have hbound : Summable (fun j : ℕ => kleinB j * (kleinM j : ℝ) * Real.exp ((kleinM j : ℝ) * R)) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (R + 3)
    have hgeom : Summable (fun j : ℕ => Real.exp (-(j : ℝ))) := by
      have h := summable_geometric_of_lt_one (le_of_lt (Real.exp_pos (-1)))
        (by rw [Real.exp_lt_one_iff]; norm_num)
      convert h using 1; funext j; rw [← Real.exp_natCast_mul]; congr 1; ring
    refine (summable_nat_add_iff N).mp ?_
    refine Summable.of_nonneg_of_le (fun j => mul_nonneg (mul_nonneg (le_of_lt (kleinB_pos _)) (Nat.cast_nonneg _))
      (le_of_lt (Real.exp_pos _))) (fun j => ?_) ((summable_nat_add_iff N).mpr hgeom)
    have hm_ge : (N : ℝ) + (j : ℝ) + 3 ≤ (kleinM (j + N) : ℝ) := by
      have h1 : (j + N + 3 : ℝ) ≤ (kleinM (j + N) : ℝ) := by exact_mod_cast kleinM_ge_add_three (j + N)
      linarith
    have hm_le_exp : (kleinM (j + N) : ℝ) ≤ Real.exp (kleinM (j + N) : ℝ) := by
      linarith [Real.add_one_le_exp (kleinM (j + N) : ℝ)]
    calc kleinB (j + N) * (kleinM (j + N) : ℝ) * Real.exp ((kleinM (j + N) : ℝ) * R)
        ≤ Real.exp (-((kleinM (j + N) : ℝ) ^ 2)) * Real.exp (kleinM (j + N) : ℝ) *
            Real.exp ((kleinM (j + N) : ℝ) * R) := by unfold kleinB; gcongr
      _ = Real.exp (-((kleinM (j + N) : ℝ) ^ 2) + (kleinM (j + N) : ℝ) + (kleinM (j + N) : ℝ) * R) := by
          rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (-((j + N : ℕ) : ℝ)) := by
          apply Real.exp_le_exp.mpr; push_cast; nlinarith
  have hbound0 : Summable (fun j : ℕ => kleinB j * Real.exp ((kleinM j : ℝ) * R)) := by
    refine Summable.of_nonneg_of_le (fun j => mul_nonneg (le_of_lt (kleinB_pos j)) (le_of_lt (Real.exp_pos _)))
      (fun j => ?_) hbound
    have hm1 : (1 : ℝ) ≤ (kleinM j : ℝ) := by have := kleinM_ge_three j; exact_mod_cast (by omega : 1 ≤ kleinM j)
    have h1 : kleinB j * 1 ≤ kleinB j * (kleinM j : ℝ) :=
      mul_le_mul_of_nonneg_left hm1 (le_of_lt (kleinB_pos j))
    rw [mul_one] at h1
    exact mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
  have hsin_bound : ∀ (m : ℕ) (z : ℂ), ‖z‖ < R →
      ‖Complex.sin ((m : ℂ) * z)‖ ≤ Real.exp ((m : ℝ) * R) ∧
      ‖Complex.cos ((m : ℂ) * z)‖ ≤ Real.exp ((m : ℝ) * R) := by
    intro m z hz
    have him : |((m : ℂ) * z).im| ≤ (m : ℝ) * R := by
      rw [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg m)]
      exact mul_le_mul_of_nonneg_left (le_trans (Complex.abs_im_le_norm z) (le_of_lt hz)) (Nat.cast_nonneg m)
    have hexp_le : ∀ w : ℂ, |w.im| ≤ (m : ℝ) * R →
        ‖Complex.exp (w * Complex.I)‖ ≤ Real.exp ((m : ℝ) * R) ∧
        ‖Complex.exp (-w * Complex.I)‖ ≤ Real.exp ((m : ℝ) * R) := by
      intro w hw
      rw [Complex.norm_exp, Complex.norm_exp]
      simp only [Complex.mul_re, Complex.I_re, mul_zero, Complex.I_im, mul_one, zero_sub,
        Complex.neg_re, Complex.neg_im, neg_neg]
      constructor <;> apply Real.exp_le_exp.mpr <;> linarith [neg_le_abs w.im, le_abs_self w.im]
    have hb := hexp_le ((m : ℂ) * z) him
    constructor
    · rw [Complex.sin, norm_div, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
      calc ‖Complex.exp (-((m : ℂ) * z) * Complex.I) - Complex.exp ((m : ℂ) * z * Complex.I)‖ / 2
          ≤ (‖Complex.exp (-((m : ℂ) * z) * Complex.I)‖ + ‖Complex.exp ((m : ℂ) * z * Complex.I)‖) / 2 := by
            gcongr; exact norm_sub_le _ _
        _ ≤ (Real.exp ((m : ℝ) * R) + Real.exp ((m : ℝ) * R)) / 2 := by linarith [hb.1, hb.2]
        _ = Real.exp ((m : ℝ) * R) := by ring
    · rw [Complex.cos, norm_div, Complex.norm_ofNat]
      calc ‖Complex.exp ((m : ℂ) * z * Complex.I) + Complex.exp (-((m : ℂ) * z) * Complex.I)‖ / 2
          ≤ (‖Complex.exp ((m : ℂ) * z * Complex.I)‖ + ‖Complex.exp (-((m : ℂ) * z) * Complex.I)‖) / 2 := by
            gcongr; exact norm_add_le _ _
        _ ≤ (Real.exp ((m : ℝ) * R) + Real.exp ((m : ℝ) * R)) / 2 := by linarith [hb.1, hb.2]
        _ = Real.exp ((m : ℝ) * R) := by ring
  have hhd := hasDerivAt_tsum_of_isPreconnected (g := fun j (z : ℂ) => (kleinB j : ℂ) * Complex.sin ((kleinM j : ℂ) * z))
    (g' := fun j (z : ℂ) => (kleinB j : ℂ) * (kleinM j : ℂ) * Complex.cos ((kleinM j : ℂ) * z))
    (u := fun j => kleinB j * (kleinM j : ℝ) * Real.exp ((kleinM j : ℝ) * R))
    (t := Metric.ball (0 : ℂ) R) hbound Metric.isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected
    (fun j z _ => by
      have h1 : HasDerivAt (fun w : ℂ => Complex.sin ((kleinM j : ℂ) * w))
          (Complex.cos ((kleinM j : ℂ) * z) * (kleinM j : ℂ)) z :=
        (Complex.hasDerivAt_sin _).comp z (by simpa using (hasDerivAt_id z).const_mul (kleinM j : ℂ))
      convert h1.const_mul (kleinB j : ℂ) using 1; ring)
    (fun j z hz => by
      rw [Metric.mem_ball, dist_zero_right] at hz
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (kleinB_pos j),
        Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (hsin_bound (kleinM j) z hz).2
        (mul_nonneg (le_of_lt (kleinB_pos j)) (Nat.cast_nonneg (kleinM j))))
    (y₀ := (0 : ℂ)) (Metric.mem_ball_self hR)
    (by
      refine Summable.of_norm_bounded hbound0 fun j => ?_
      rw [mul_zero, Complex.sin_zero, mul_zero, norm_zero]
      exact mul_nonneg (le_of_lt (kleinB_pos j)) (le_of_lt (Real.exp_pos _)))
    (Metric.mem_ball.mpr (by rw [dist_zero_right]; dsimp only [R]; linarith))
  exact hhd.differentiableAt

/-- For `0 < c < 1`, there exists `δ > 0` such that `1 + c² - 2c cos z ≠ 0` on the open strip
`{z : ℂ | |z.im| < 2 * δ}`, hence `kleinKC c` is holomorphic on `{|z.im| < 2 * δ}`. -/
lemma kleinKC_holomorphic_strip {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ δ : ℝ, 0 < δ ∧
      DifferentiableOn ℂ (kleinKC c) {z : ℂ | |z.im| < 2 * δ} := by
  -- Use `|cos(x + iy) - cos x| ≤ |cosh y - 1| + |sinh y| → 0` as `y → 0`, uniformly in `x`!
  have hden_pos : 0 < (1 - c) ^ 2 := sq_pos_of_pos (by linarith)
  have htend : Tendsto (fun y : ℝ => |Real.cosh y - 1| + |Real.sinh y|) (𝓝 0) (𝓝 0) := by
    have hc1 : Continuous (fun y : ℝ => |Real.cosh y - 1|) :=
      (Real.continuous_cosh.sub continuous_const).abs
    have h1 : Tendsto (fun y : ℝ => |Real.cosh y - 1|) (𝓝 0) (𝓝 0) := by
      simpa [Real.cosh_zero] using hc1.continuousAt (x := (0 : ℝ)).tendsto
    have hc2 : Continuous (fun y : ℝ => |Real.sinh y|) := Real.continuous_sinh.abs
    have h2 : Tendsto (fun y : ℝ => |Real.sinh y|) (𝓝 0) (𝓝 0) := by
      simpa [Real.sinh_zero] using hc2.continuousAt (x := (0 : ℝ)).tendsto
    simpa using h1.add h2
  rw [Metric.tendsto_nhds_nhds] at htend
  obtain ⟨r, hr_pos, hr⟩ := htend ((1 - c) ^ 2 / (4 * c)) (by positivity)
  refine ⟨r / 2, by positivity, fun z hz => ?_⟩
  have hz_im : |z.im| < r := by
    have : 2 * (r / 2) = r := by ring
    exact lt_of_lt_of_eq hz this
  have hcos_close : ‖Complex.cos z - (Real.cos z.re : ℂ)‖ < (1 - c) ^ 2 / (4 * c) := by
    have hcos_eq : Complex.cos z =
        ((Real.cos z.re * Real.cosh z.im : ℝ) : ℂ) -
          ((Real.sin z.re * Real.sinh z.im : ℝ) : ℂ) * Complex.I := by
      have hz_split : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
      conv_lhs => rw [hz_split]
      rw [Complex.cos_add, Complex.cos_mul_I, Complex.sin_mul_I]
      push_cast; ring
    rw [hcos_eq]
    have hrew : ((Real.cos z.re * Real.cosh z.im : ℝ) : ℂ) -
        ((Real.sin z.re * Real.sinh z.im : ℝ) : ℂ) * Complex.I - (Real.cos z.re : ℂ) =
        ((Real.cos z.re * (Real.cosh z.im - 1) : ℝ) : ℂ) -
          ((Real.sin z.re * Real.sinh z.im : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hrew]
    have htri := norm_sub_le ((Real.cos z.re * (Real.cosh z.im - 1) : ℝ) : ℂ)
      (((Real.sin z.re * Real.sinh z.im : ℝ) : ℂ) * Complex.I)
    simp only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs] at htri
    have h1 : |Real.cos z.re| * |Real.cosh z.im - 1| ≤ |Real.cosh z.im - 1| :=
      mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
    have h2 : |Real.sin z.re| * |Real.sinh z.im| ≤ |Real.sinh z.im| :=
      mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)
    have hr_z := hr (by simpa [Real.dist_eq] using hz_im)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))] at hr_z
    linarith
  have hne : (1 + (c : ℂ) ^ 2 - 2 * (c : ℂ) * Complex.cos z) ≠ 0 := by
    intro h0
    have hreal_ge : (1 - c) ^ 2 ≤ 1 + c ^ 2 - 2 * c * Real.cos z.re := by
      have := Real.cos_le_one z.re; nlinarith
    have hdiff_eq : ((1 + c ^ 2 - 2 * c * Real.cos z.re : ℝ) : ℂ) =
        2 * (c : ℂ) * (Complex.cos z - (Real.cos z.re : ℂ)) := by
      have : (1 + (c : ℂ) ^ 2 - 2 * (c : ℂ) * Complex.cos z) = 0 := h0
      push_cast
      linear_combination this
    have hnorm := congrArg norm hdiff_eq
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith),
      norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hc0] at hnorm
    have hlt : 2 * c * ‖Complex.cos z - (Real.cos z.re : ℂ)‖ < (1 - c) ^ 2 / 2 := by
      have := mul_lt_mul_of_pos_left hcos_close (by positivity : 0 < 2 * c)
      have hsimp : 2 * c * ((1 - c) ^ 2 / (4 * c)) = (1 - c) ^ 2 / 2 := by field_simp [ne_of_gt hc0]; ring
      linarith
    linarith
  have hopen : IsOpen {w : ℂ | |w.im| < 2 * (r / 2)} :=
    isOpen_lt (Complex.continuous_im.abs) continuous_const
  have hdiff : DifferentiableAt ℂ (fun w : ℂ => (1 + (c : ℂ) ^ 2 - 2 * (c : ℂ) * Complex.cos w)⁻¹) z :=
    ((differentiableAt_const _).sub ((differentiableAt_const _).mul (Complex.differentiableAt_cos))).inv hne
  exact hdiff.differentiableWithinAt

/-- Complex angular integrand `H_C(z, u) = kleinFC(z + (q+1)u) * kleinKC c (z + q u)`. -/
noncomputable def kleinHC (c : ℝ) (n₀ : ℕ) (z : ℂ) (u : ℝ) : ℂ :=
  kleinFC (z + (((kleinPrime n₀ + 1 : ℕ) : ℝ) * u : ℝ)) *
    kleinKC c (z + ((kleinPrime n₀ : ℝ) * u : ℝ))

/-- Complex `z`-derivative of `kleinHC`. -/
noncomputable def kleinHzC (c : ℝ) (n₀ : ℕ) (z : ℂ) (u : ℝ) : ℂ :=
  deriv kleinFC (z + (((kleinPrime n₀ + 1 : ℕ) : ℝ) * u : ℝ)) *
    kleinKC c (z + ((kleinPrime n₀ : ℝ) * u : ℝ)) +
  kleinFC (z + (((kleinPrime n₀ + 1 : ℕ) : ℝ) * u : ℝ)) *
    deriv (kleinKC c) (z + ((kleinPrime n₀ : ℝ) * u : ℝ))

lemma kleinHC_real (c : ℝ) (n₀ : ℕ) (x u : ℝ) :
    kleinHC c n₀ (x : ℂ) u = (kleinH c n₀ x u : ℂ) := by
  unfold kleinHC kleinH
  rw [← Complex.ofReal_add, ← Complex.ofReal_add, kleinFC_real, kleinKC_real, Complex.ofReal_mul]

/-- Any `2π`-periodic continuous function on `{z : ℂ | |z.im| ≤ δ}` is uniformly bounded there. -/
lemma complex_strip_periodic_bounded {δ : ℝ} (hδ : 0 ≤ δ) {f : ℂ → ℂ}
    (hf_cont : ContinuousOn f {z : ℂ | |z.im| ≤ δ})
    (hf_per : ∀ z, |z.im| ≤ δ → f (z + (2 * Real.pi : ℝ)) = f z) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, |z.im| ≤ δ → ‖f z‖ ≤ M := by
  let K : Set ℂ := Complex.equivRealProdCLM.symm '' (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (-δ) δ)
  have hK_comp : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
  have hK_sub : K ⊆ {z : ℂ | |z.im| ≤ δ} := by
    rintro _ ⟨⟨x, y⟩, ⟨_, hy⟩, rfl⟩
    change |y| ≤ δ
    exact abs_le.mpr hy
  have hK_ne : K.Nonempty := ⟨0, ⟨(0, 0), ⟨⟨le_rfl, by positivity⟩, ⟨by linarith, hδ⟩⟩, by simp⟩⟩
  obtain ⟨z₀, _, hz₀⟩ := hK_comp.exists_isMaxOn hK_ne (hf_cont.mono hK_sub).norm
  refine ⟨‖f z₀‖, norm_nonneg _, fun z hz => ?_⟩
  set k : ℤ := ⌊z.re / (2 * Real.pi)⌋
  set w : ℂ := z - ((k : ℝ) * (2 * Real.pi) : ℝ)
  have hw_im : w.im = z.im := by simp [w]
  have hw_re : w.re ∈ Icc (0 : ℝ) (2 * Real.pi) := by
    have hle := Int.floor_le (z.re / (2 * Real.pi))
    have hlt := Int.lt_floor_add_one (z.re / (2 * Real.pi))
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    simp only [w, Complex.sub_re, Complex.ofReal_re]
    constructor
    · have := (le_div_iff₀ h2pi).mp hle; linarith
    · have := (div_lt_iff₀ h2pi).mp hlt; linarith
  have hw_K : w ∈ K := by
    refine ⟨(w.re, w.im), ⟨hw_re, abs_le.mp (by rwa [hw_im])⟩, ?_⟩
    exact Complex.ext (by simp) (by simp)
  have hshift : ∀ n : ℤ, f (w + ((n : ℝ) * (2 * Real.pi) : ℝ)) = f w := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have hrew : w + ((((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) : ℝ) =
          (w + (((n : ℤ) : ℝ) * (2 * Real.pi) : ℝ)) + (2 * Real.pi : ℝ) := by
        push_cast; ring
      have him : |(w + (((n : ℤ) : ℝ) * (2 * Real.pi) : ℝ)).im| ≤ δ := by
        simp [hw_im, hz]
      rw [hrew, hf_per _ him, ih]
    | pred n ih =>
      have hrew : (w + (((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) : ℝ)) + (2 * Real.pi : ℝ) =
          w + (((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) : ℝ) := by
        push_cast; ring
      have him : |(w + (((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) : ℝ)).im| ≤ δ := by
        simp [hw_im, hz]
      rw [← hf_per _ him, hrew, ih]
  have hzw : f z = f w := by
    have : z = w + ((k : ℝ) * (2 * Real.pi) : ℝ) := by dsimp only [w]; ring
    rw [this, hshift k]
  rw [hzw]
  exact hz₀ hw_K

/-- Uniform holomorphic bounds and `C¹`-Lipschitz bounds for `kleinHC` on a closed strip `{|Im z| ≤ δ}`. -/
lemma kleinHC_strip_bounds {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (n₀ : ℕ) :
    ∃ δ M₀ M₁ M₂ : ℝ, 0 < δ ∧ 0 < M₀ ∧ 0 < M₁ ∧ 0 < M₂ ∧
      DifferentiableOn ℂ (kleinKC c) {z : ℂ | |z.im| < 2 * δ} ∧
      (∀ z u, |z.im| ≤ δ → HasDerivAt (fun w : ℂ => kleinHC c n₀ w u) (kleinHzC c n₀ z u) z) ∧
      (∀ z u, |z.im| ≤ δ → ‖kleinHC c n₀ z u‖ ≤ M₀) ∧
      (∀ z u, |z.im| ≤ δ → ‖kleinHzC c n₀ z u‖ ≤ M₁) ∧
      (∀ z₁ z₂ u, |z₁.im| ≤ δ → |z₂.im| ≤ δ →
        ‖kleinHC c n₀ z₁ u - kleinHC c n₀ z₂ u‖ ≤ M₁ * ‖z₁ - z₂‖) ∧
      (∀ z₁ z₂ u, |z₁.im| ≤ δ → |z₂.im| ≤ δ →
        ‖kleinHzC c n₀ z₁ u - kleinHzC c n₀ z₂ u‖ ≤ M₂ * ‖z₁ - z₂‖) ∧
      (∀ z₁ z₂ u, |z₁.im| ≤ δ → |z₂.im| ≤ δ →
        ‖kleinHC c n₀ z₂ u - kleinHC c n₀ z₁ u - kleinHzC c n₀ z₁ u * (z₂ - z₁)‖ ≤
          M₂ * ‖z₂ - z₁‖ ^ 2) := by
  obtain ⟨δ, hδ_pos, hK_diff⟩ := kleinKC_holomorphic_strip hc0 hc1
  have hopen : IsOpen {z : ℂ | |z.im| < 2 * δ} :=
    isOpen_lt Complex.continuous_im.abs continuous_const
  have hsub : {z : ℂ | |z.im| ≤ δ} ⊆ {z : ℂ | |z.im| < 2 * δ} := fun z hz => by
    change |z.im| < 2 * δ; linarith [show |z.im| ≤ δ from hz]
  have hF_an : AnalyticOnNhd ℂ kleinFC Set.univ :=
    kleinFC_differentiable.differentiableOn.analyticOnNhd isOpen_univ
  have hK_an : AnalyticOnNhd ℂ (kleinKC c) {z : ℂ | |z.im| < 2 * δ} :=
    hK_diff.analyticOnNhd hopen
  have hF1_an := hF_an.deriv
  have hF2_an := hF1_an.deriv
  have hK1_an := hK_an.deriv
  have hK2_an := hK1_an.deriv
  have hper_deriv : ∀ (f : ℂ → ℂ), (∀ z, |z.im| ≤ δ → f (z + (2 * Real.pi : ℝ)) = f z) →
      (∀ z, |z.im| < 2 * δ → f (z + (2 * Real.pi : ℝ)) = f z) →
      ∀ z, |z.im| ≤ δ → deriv f (z + (2 * Real.pi : ℝ)) = deriv f z := by
    intro f _ hper2 z hz
    have hnhds : {w : ℂ | |w.im| < 2 * δ} ∈ 𝓝 z := hopen.mem_nhds (hsub hz)
    have hev : (fun w : ℂ => f (w + (2 * Real.pi : ℝ))) =ᶠ[𝓝 z] f :=
      Filter.eventually_of_mem hnhds fun w hw => hper2 w hw
    rw [← hev.deriv_eq, deriv_comp_add_const]
  have hF_per2 : ∀ z : ℂ, |z.im| < 2 * δ → kleinFC (z + (2 * Real.pi : ℝ)) = kleinFC z :=
    fun z _ => kleinFC_periodic z
  have hK_per2 : ∀ z : ℂ, |z.im| < 2 * δ → kleinKC c (z + (2 * Real.pi : ℝ)) = kleinKC c z :=
    fun z _ => kleinKC_periodic c z
  have hF1_per2 : ∀ z : ℂ, |z.im| < 2 * δ → deriv kleinFC (z + (2 * Real.pi : ℝ)) = deriv kleinFC z := fun z _ => by
    have heq : (fun w : ℂ => kleinFC (w + (2 * Real.pi : ℝ))) = kleinFC := funext kleinFC_periodic
    have := deriv_comp_add_const kleinFC ((2 * Real.pi : ℝ) : ℂ) z
    rw [heq] at this; exact this.symm
  have hK1_per2 : ∀ z : ℂ, |z.im| < 2 * δ → deriv (kleinKC c) (z + (2 * Real.pi : ℝ)) = deriv (kleinKC c) z := fun z _ => by
    have heq : (fun w : ℂ => kleinKC c (w + (2 * Real.pi : ℝ))) = kleinKC c := funext (kleinKC_periodic c)
    have := deriv_comp_add_const (kleinKC c) ((2 * Real.pi : ℝ) : ℂ) z
    rw [heq] at this; exact this.symm
  obtain ⟨bF0, hbF0, hF0⟩ := complex_strip_periodic_bounded (le_of_lt hδ_pos)
    (fun z _ => (hF_an z (mem_univ _)).continuousAt.continuousWithinAt) (fun z _ => kleinFC_periodic z)
  obtain ⟨bF1, hbF1, hF1⟩ := complex_strip_periodic_bounded (le_of_lt hδ_pos)
    (fun z _ => (hF1_an z (mem_univ _)).continuousAt.continuousWithinAt) (fun z hz => hF1_per2 z (hsub hz))
  obtain ⟨bF2, hbF2, hF2⟩ := complex_strip_periodic_bounded (le_of_lt hδ_pos)
    (fun z _ => (hF2_an z (mem_univ _)).continuousAt.continuousWithinAt)
    (hper_deriv (deriv kleinFC) (fun z hz => hF1_per2 z (hsub hz)) hF1_per2)
  obtain ⟨bK0, hbK0, hK0⟩ := complex_strip_periodic_bounded (le_of_lt hδ_pos)
    (fun z hz => (hK_an z (hsub hz)).continuousAt.continuousWithinAt) (fun z _ => kleinKC_periodic c z)
  obtain ⟨bK1, hbK1, hK1⟩ := complex_strip_periodic_bounded (le_of_lt hδ_pos)
    (fun z hz => (hK1_an z (hsub hz)).continuousAt.continuousWithinAt) (fun z hz => hK1_per2 z (hsub hz))
  obtain ⟨bK2, hbK2, hK2⟩ := complex_strip_periodic_bounded (le_of_lt hδ_pos)
    (fun z hz => (hK2_an z (hsub hz)).continuousAt.continuousWithinAt)
    (hper_deriv (deriv (kleinKC c)) (fun z hz => hK1_per2 z (hsub hz)) hK1_per2)
  set M₀ := bF0 * bK0 + 1
  set M₁ := bF1 * bK0 + bF0 * bK1 + 1
  set M₂ := bF2 * bK0 + 2 * bF1 * bK1 + bF0 * bK2 + 1
  have hM0 : 0 < M₀ := by positivity
  have hM1 : 0 < M₁ := by positivity
  have hM2 : 0 < M₂ := by positivity
  have hadd_im : ∀ (z : ℂ) (r : ℝ), (z + (r : ℂ)).im = z.im := fun z r => by simp
  have hHC_deriv : ∀ z u, |z.im| ≤ δ →
      HasDerivAt (fun w : ℂ => kleinHC c n₀ w u) (kleinHzC c n₀ z u) z := by
    intro z u hz
    unfold kleinHC kleinHzC
    have hdF : HasDerivAt (fun w : ℂ => kleinFC (w + (((kleinPrime n₀ + 1 : ℕ) : ℝ) * u : ℝ)))
        (deriv kleinFC (z + (((kleinPrime n₀ + 1 : ℕ) : ℝ) * u : ℝ))) z := by
      simpa [Function.comp_def] using
        (hF_an _ (mem_univ _)).differentiableAt.hasDerivAt.comp z ((hasDerivAt_id z).add_const _)
    have hdK : HasDerivAt (fun w : ℂ => kleinKC c (w + ((kleinPrime n₀ : ℝ) * u : ℝ)))
        (deriv (kleinKC c) (z + ((kleinPrime n₀ : ℝ) * u : ℝ))) z := by
      have him : |(z + ((kleinPrime n₀ : ℝ) * u : ℝ)).im| < 2 * δ := by
        rw [hadd_im]; exact hsub hz
      simpa [Function.comp_def] using
        (hK_an _ him).differentiableAt.hasDerivAt.comp z ((hasDerivAt_id z).add_const _)
    exact hdF.mul hdK
  have hHzz_deriv : ∀ z u, |z.im| ≤ δ →
      HasDerivAt (fun w : ℂ => kleinHzC c n₀ w u)
        (deriv (deriv kleinFC) (z + (((kleinPrime n₀ + 1 : ℕ) : ℝ) * u : ℝ)) *
          kleinKC c (z + ((kleinPrime n₀ : ℝ) * u : ℝ)) +
         2 * deriv kleinFC (z + (((kleinPrime n₀ + 1 : ℕ) : ℝ) * u : ℝ)) *
          deriv (kleinKC c) (z + ((kleinPrime n₀ : ℝ) * u : ℝ)) +
         kleinFC (z + (((kleinPrime n₀ + 1 : ℕ) : ℝ) * u : ℝ)) *
          deriv (deriv (kleinKC c)) (z + ((kleinPrime n₀ : ℝ) * u : ℝ))) z := by
    intro z u hz
    unfold kleinHzC
    have him : |(z + ((kleinPrime n₀ : ℝ) * u : ℝ)).im| < 2 * δ := by rw [hadd_im]; exact hsub hz
    have hdF0 : HasDerivAt (fun w : ℂ => kleinFC (w + (((kleinPrime n₀ + 1 : ℕ) : ℝ) * u : ℝ)))
        (deriv kleinFC (z + (((kleinPrime n₀ + 1 : ℕ) : ℝ) * u : ℝ))) z := by
      simpa [Function.comp_def] using
        (hF_an _ (mem_univ _)).differentiableAt.hasDerivAt.comp z ((hasDerivAt_id z).add_const _)
    have hdF1 : HasDerivAt (fun w : ℂ => deriv kleinFC (w + (((kleinPrime n₀ + 1 : ℕ) : ℝ) * u : ℝ)))
        (deriv (deriv kleinFC) (z + (((kleinPrime n₀ + 1 : ℕ) : ℝ) * u : ℝ))) z := by
      simpa [Function.comp_def] using
        (hF1_an _ (mem_univ _)).differentiableAt.hasDerivAt.comp z ((hasDerivAt_id z).add_const _)
    have hdK0 : HasDerivAt (fun w : ℂ => kleinKC c (w + ((kleinPrime n₀ : ℝ) * u : ℝ)))
        (deriv (kleinKC c) (z + ((kleinPrime n₀ : ℝ) * u : ℝ))) z := by
      simpa [Function.comp_def] using
        (hK_an _ him).differentiableAt.hasDerivAt.comp z ((hasDerivAt_id z).add_const _)
    have hdK1 : HasDerivAt (fun w : ℂ => deriv (kleinKC c) (w + ((kleinPrime n₀ : ℝ) * u : ℝ)))
        (deriv (deriv (kleinKC c)) (z + ((kleinPrime n₀ : ℝ) * u : ℝ))) z := by
      simpa [Function.comp_def] using
        (hK1_an _ him).differentiableAt.hasDerivAt.comp z ((hasDerivAt_id z).add_const _)
    convert (hdF1.mul hdK0).add (hdF0.mul hdK1) using 1; ring
  have hHC_le : ∀ z u, |z.im| ≤ δ → ‖kleinHC c n₀ z u‖ ≤ M₀ := fun z u hz => by
    unfold kleinHC; rw [norm_mul]
    have h1 := mul_le_mul (hF0 (z + (((kleinPrime n₀ + 1 : ℕ) : ℝ) * u : ℝ)) (by simp [hz]))
      (hK0 (z + ((kleinPrime n₀ : ℝ) * u : ℝ)) (by simp [hz])) (norm_nonneg _) hbF0
    dsimp only [M₀]; linarith
  have hHzC_le : ∀ z u, |z.im| ≤ δ → ‖kleinHzC c n₀ z u‖ ≤ M₁ := fun z u hz => by
    unfold kleinHzC
    have ht := norm_add_le
      (deriv kleinFC (z + (((kleinPrime n₀ + 1 : ℕ) : ℝ) * u : ℝ)) * kleinKC c (z + ((kleinPrime n₀ : ℝ) * u : ℝ)))
      (kleinFC (z + (((kleinPrime n₀ + 1 : ℕ) : ℝ) * u : ℝ)) * deriv (kleinKC c) (z + ((kleinPrime n₀ : ℝ) * u : ℝ)))
    rw [norm_mul, norm_mul] at ht
    have h1 := mul_le_mul (hF1 (z + (((kleinPrime n₀ + 1 : ℕ) : ℝ) * u : ℝ)) (by simp [hz]))
      (hK0 (z + ((kleinPrime n₀ : ℝ) * u : ℝ)) (by simp [hz])) (norm_nonneg _) hbF1
    have h2 := mul_le_mul (hF0 (z + (((kleinPrime n₀ + 1 : ℕ) : ℝ) * u : ℝ)) (by simp [hz]))
      (hK1 (z + ((kleinPrime n₀ : ℝ) * u : ℝ)) (by simp [hz])) (norm_nonneg _) hbF0
    dsimp only [M₁]; linarith
  have hHzzC_le : ∀ z u, |z.im| ≤ δ →
      ‖deriv (deriv kleinFC) (z + (((kleinPrime n₀ + 1 : ℕ) : ℝ) * u : ℝ)) *
          kleinKC c (z + ((kleinPrime n₀ : ℝ) * u : ℝ)) +
        2 * deriv kleinFC (z + (((kleinPrime n₀ + 1 : ℕ) : ℝ) * u : ℝ)) *
          deriv (kleinKC c) (z + ((kleinPrime n₀ : ℝ) * u : ℝ)) +
        kleinFC (z + (((kleinPrime n₀ + 1 : ℕ) : ℝ) * u : ℝ)) *
          deriv (deriv (kleinKC c)) (z + ((kleinPrime n₀ : ℝ) * u : ℝ))‖ ≤ M₂ := by
    intro z u hz
    have ht1 := norm_add_le
      (deriv (deriv kleinFC) (z + (((kleinPrime n₀ + 1 : ℕ) : ℝ) * u : ℝ)) * kleinKC c (z + ((kleinPrime n₀ : ℝ) * u : ℝ)) +
        2 * deriv kleinFC (z + (((kleinPrime n₀ + 1 : ℕ) : ℝ) * u : ℝ)) * deriv (kleinKC c) (z + ((kleinPrime n₀ : ℝ) * u : ℝ)))
      (kleinFC (z + (((kleinPrime n₀ + 1 : ℕ) : ℝ) * u : ℝ)) * deriv (deriv (kleinKC c)) (z + ((kleinPrime n₀ : ℝ) * u : ℝ)))
    have ht2 := norm_add_le
      (deriv (deriv kleinFC) (z + (((kleinPrime n₀ + 1 : ℕ) : ℝ) * u : ℝ)) * kleinKC c (z + ((kleinPrime n₀ : ℝ) * u : ℝ)))
      (2 * deriv kleinFC (z + (((kleinPrime n₀ + 1 : ℕ) : ℝ) * u : ℝ)) * deriv (kleinKC c) (z + ((kleinPrime n₀ : ℝ) * u : ℝ)))
    rw [norm_mul] at ht1
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat] at ht2
    have h1 := mul_le_mul (hF2 (z + (((kleinPrime n₀ + 1 : ℕ) : ℝ) * u : ℝ)) (by simp [hz]))
      (hK0 (z + ((kleinPrime n₀ : ℝ) * u : ℝ)) (by simp [hz])) (norm_nonneg _) hbF2
    have h2 := mul_le_mul (hF1 (z + (((kleinPrime n₀ + 1 : ℕ) : ℝ) * u : ℝ)) (by simp [hz]))
      (hK1 (z + ((kleinPrime n₀ : ℝ) * u : ℝ)) (by simp [hz])) (norm_nonneg _) hbF1
    have h3 := mul_le_mul (hF0 (z + (((kleinPrime n₀ + 1 : ℕ) : ℝ) * u : ℝ)) (by simp [hz]))
      (hK2 (z + ((kleinPrime n₀ : ℝ) * u : ℝ)) (by simp [hz])) (norm_nonneg _) hbF0
    dsimp only [M₂]; linarith
  -- Segment-integral Lipschitz & Taylor bounds on the convex closed strip `{|Im z| ≤ δ}`:
  have hseg_im : ∀ {z₁ z₂ : ℂ}, |z₁.im| ≤ δ → |z₂.im| ≤ δ → ∀ s ∈ Icc (0 : ℝ) 1,
      |(z₁ + (s : ℂ) * (z₂ - z₁)).im| ≤ δ := by
    intro z₁ z₂ hz1 hz2 s hs
    have him : (z₁ + (s : ℂ) * (z₂ - z₁)).im = (1 - s) * z₁.im + s * z₂.im := by
      simp [Complex.mul_im]; ring
    rw [him]
    have h1 := abs_add_le ((1 - s) * z₁.im) (s * z₂.im)
    have h1s : 0 ≤ 1 - s := by linarith [hs.2]
    rw [abs_mul, abs_mul, abs_of_nonneg h1s, abs_of_nonneg hs.1] at h1
    nlinarith [hs.1, hs.2]
  have hHC_lip : ∀ z₁ z₂ u, |z₁.im| ≤ δ → |z₂.im| ≤ δ →
      ‖kleinHC c n₀ z₁ u - kleinHC c n₀ z₂ u‖ ≤ M₁ * ‖z₁ - z₂‖ := by
    intro z₁ z₂ u hz1 hz2
    let γ : ℝ → ℂ := fun s => z₂ + (s : ℂ) * (z₁ - z₂)
    have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (z₁ - z₂) s := fun s => by
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) s := (hasDerivAt_id s).ofReal_comp
      simpa [γ, one_mul] using (h1.mul_const (z₁ - z₂)).const_add z₂
    have hf_deriv : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => kleinHC c n₀ (γ t) u) (kleinHzC c n₀ (γ s) u * (z₁ - z₂)) s := by
      intro s hs
      have hcomp := (hHC_deriv (γ s) u (hseg_im hz2 hz1 s hs)).scomp s (hγ_deriv s)
      simpa [Function.comp_def, smul_eq_mul, mul_comm] using hcomp
    have hcont_g : ContinuousOn (fun s : ℝ => kleinHzC c n₀ (γ s) u * (z₁ - z₂)) (Icc 0 1) := by
      refine ContinuousOn.mul ?_ continuousOn_const
      intro s hs
      have hd := (hHzz_deriv (γ s) u (hseg_im hz2 hz1 s hs)).continuousAt
      have hγc : Continuous γ := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      exact (hd.comp hγc.continuousAt).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => by rw [Set.uIcc_of_le zero_le_one] at hs; exact hf_deriv s hs)
      (hcont_g.intervalIntegrable_of_Icc zero_le_one)
    have hγ1 : γ 1 = z₁ := by simp [γ]
    have hγ0 : γ 0 = z₂ := by simp [γ]
    rw [hγ1, hγ0] at hftc
    rw [← hftc]
    calc ‖∫ s in (0 : ℝ)..1, kleinHzC c n₀ (γ s) u * (z₁ - z₂)‖
        ≤ ∫ s in (0 : ℝ)..1, ‖kleinHzC c n₀ (γ s) u * (z₁ - z₂)‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ _ in (0 : ℝ)..1, (M₁ * ‖z₁ - z₂‖) := by
          refine intervalIntegral.integral_mono_on zero_le_one
            (hcont_g.norm.intervalIntegrable_of_Icc zero_le_one) intervalIntegrable_const fun s hs => ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hHzC_le (γ s) u (hseg_im hz2 hz1 s hs)) (norm_nonneg _)
      _ = M₁ * ‖z₁ - z₂‖ := by simp
  have hHzC_lip : ∀ z₁ z₂ u, |z₁.im| ≤ δ → |z₂.im| ≤ δ →
      ‖kleinHzC c n₀ z₁ u - kleinHzC c n₀ z₂ u‖ ≤ M₂ * ‖z₁ - z₂‖ := by
    intro z₁ z₂ u hz1 hz2
    let γ : ℝ → ℂ := fun s => z₂ + (s : ℂ) * (z₁ - z₂)
    have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (z₁ - z₂) s := fun s => by
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) s := (hasDerivAt_id s).ofReal_comp
      simpa [γ, one_mul] using (h1.mul_const (z₁ - z₂)).const_add z₂
    let g' : ℂ → ℂ := fun z =>
      deriv (deriv kleinFC) (z + (((kleinPrime n₀ + 1 : ℕ) : ℝ) * u : ℝ)) *
        kleinKC c (z + ((kleinPrime n₀ : ℝ) * u : ℝ)) +
      2 * deriv kleinFC (z + (((kleinPrime n₀ + 1 : ℕ) : ℝ) * u : ℝ)) *
        deriv (kleinKC c) (z + ((kleinPrime n₀ : ℝ) * u : ℝ)) +
      kleinFC (z + (((kleinPrime n₀ + 1 : ℕ) : ℝ) * u : ℝ)) *
        deriv (deriv (kleinKC c)) (z + ((kleinPrime n₀ : ℝ) * u : ℝ))
    have hf_deriv : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => kleinHzC c n₀ (γ t) u) (g' (γ s) * (z₁ - z₂)) s := by
      intro s hs
      have hcomp := (hHzz_deriv (γ s) u (hseg_im hz2 hz1 s hs)).scomp s (hγ_deriv s)
      simpa [Function.comp_def, smul_eq_mul, mul_comm, g'] using hcomp
    have hcont_g : ContinuousOn (fun s : ℝ => g' (γ s) * (z₁ - z₂)) (Icc 0 1) := by
      refine ContinuousOn.mul ?_ continuousOn_const
      intro s hs
      have him : |(γ s + ((kleinPrime n₀ : ℝ) * u : ℝ)).im| < 2 * δ := by
        rw [hadd_im]; exact hsub (hseg_im hz2 hz1 s hs)
      have hγ_cont : ContinuousAt γ s :=
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
      have hadd1 : ContinuousAt (fun w : ℂ => w + (((kleinPrime n₀ + 1 : ℕ) : ℝ) * u : ℝ)) (γ s) :=
        (continuous_id.add continuous_const).continuousAt
      have hadd2 : ContinuousAt (fun w : ℂ => w + ((kleinPrime n₀ : ℝ) * u : ℝ)) (γ s) :=
        (continuous_id.add continuous_const).continuousAt
      have h1 : ContinuousAt (fun w => deriv (deriv kleinFC) (w + (((kleinPrime n₀ + 1 : ℕ) : ℝ) * u : ℝ))) (γ s) :=
        (hF2_an _ (mem_univ _)).continuousAt.comp hadd1
      have h2 : ContinuousAt (fun w => kleinKC c (w + ((kleinPrime n₀ : ℝ) * u : ℝ))) (γ s) := by
        simpa [Function.comp_def] using
          (ContinuousAt.comp (f := fun w : ℂ => w + ((kleinPrime n₀ : ℝ) * u : ℝ)) (g := kleinKC c)
            (hK_an _ him).continuousAt hadd2)
      have h3 : ContinuousAt (fun w => deriv kleinFC (w + (((kleinPrime n₀ + 1 : ℕ) : ℝ) * u : ℝ))) (γ s) := by
        simpa [Function.comp_def] using (hF1_an _ (mem_univ _)).continuousAt.comp hadd1
      have h4 : ContinuousAt (fun w => deriv (kleinKC c) (w + ((kleinPrime n₀ : ℝ) * u : ℝ))) (γ s) := by
        simpa [Function.comp_def] using
          (ContinuousAt.comp (f := fun w : ℂ => w + ((kleinPrime n₀ : ℝ) * u : ℝ)) (g := deriv (kleinKC c))
            (hK1_an _ him).continuousAt hadd2)
      have h5 : ContinuousAt (fun w => kleinFC (w + (((kleinPrime n₀ + 1 : ℕ) : ℝ) * u : ℝ))) (γ s) := by
        simpa [Function.comp_def] using (hF_an _ (mem_univ _)).continuousAt.comp hadd1
      have h6 : ContinuousAt (fun w => deriv (deriv (kleinKC c)) (w + ((kleinPrime n₀ : ℝ) * u : ℝ))) (γ s) := by
        simpa [Function.comp_def] using
          (ContinuousAt.comp (f := fun w : ℂ => w + ((kleinPrime n₀ : ℝ) * u : ℝ)) (g := deriv (deriv (kleinKC c)))
            (hK2_an _ him).continuousAt hadd2)
      have hg' : ContinuousAt g' (γ s) := ((h1.mul h2).add ((continuousAt_const.mul h3).mul h4)).add (h5.mul h6)
      exact (hg'.comp hγ_cont).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => by rw [Set.uIcc_of_le zero_le_one] at hs; exact hf_deriv s hs)
      (hcont_g.intervalIntegrable_of_Icc zero_le_one)
    have hγ1 : γ 1 = z₁ := by simp [γ]
    have hγ0 : γ 0 = z₂ := by simp [γ]
    rw [hγ1, hγ0] at hftc
    rw [← hftc]
    calc ‖∫ s in (0 : ℝ)..1, g' (γ s) * (z₁ - z₂)‖
        ≤ ∫ s in (0 : ℝ)..1, ‖g' (γ s) * (z₁ - z₂)‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ _ in (0 : ℝ)..1, (M₂ * ‖z₁ - z₂‖) := by
          refine intervalIntegral.integral_mono_on zero_le_one
            (hcont_g.norm.intervalIntegrable_of_Icc zero_le_one) intervalIntegrable_const fun s hs => ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hHzzC_le (γ s) u (hseg_im hz2 hz1 s hs)) (norm_nonneg _)
      _ = M₂ * ‖z₁ - z₂‖ := by simp
  have hHC_taylor : ∀ z₁ z₂ u, |z₁.im| ≤ δ → |z₂.im| ≤ δ →
      ‖kleinHC c n₀ z₂ u - kleinHC c n₀ z₁ u - kleinHzC c n₀ z₁ u * (z₂ - z₁)‖ ≤
        M₂ * ‖z₂ - z₁‖ ^ 2 := by
    intro z₁ z₂ u hz1 hz2
    let γ : ℝ → ℂ := fun s => z₁ + (s : ℂ) * (z₂ - z₁)
    have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (z₂ - z₁) s := fun s => by
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) s := (hasDerivAt_id s).ofReal_comp
      simpa [γ, one_mul] using (h1.mul_const (z₂ - z₁)).const_add z₁
    have hf_deriv : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => kleinHC c n₀ (γ t) u - kleinHzC c n₀ z₁ u * ((t : ℂ) * (z₂ - z₁)))
          ((kleinHzC c n₀ (γ s) u - kleinHzC c n₀ z₁ u) * (z₂ - z₁)) s := by
      intro s hs
      have h1 := (hHC_deriv (γ s) u (hseg_im hz1 hz2 s hs)).scomp s (hγ_deriv s)
      have h1' : HasDerivAt (fun t : ℝ => kleinHC c n₀ (γ t) u) (kleinHzC c n₀ (γ s) u * (z₂ - z₁)) s := by
        simpa [Function.comp_def, smul_eq_mul, mul_comm] using h1
      have h2 : HasDerivAt (fun t : ℝ => kleinHzC c n₀ z₁ u * ((t : ℂ) * (z₂ - z₁)))
          (kleinHzC c n₀ z₁ u * (z₂ - z₁)) s := by
        have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) s := (hasDerivAt_id s).ofReal_comp
        simpa using (ht.mul_const (z₂ - z₁)).const_mul (kleinHzC c n₀ z₁ u)
      convert h1'.sub h2 using 1; ring
    have hcont_g : ContinuousOn (fun s : ℝ => (kleinHzC c n₀ (γ s) u - kleinHzC c n₀ z₁ u) * (z₂ - z₁)) (Icc 0 1) := by
      refine ContinuousOn.mul (ContinuousOn.sub ?_ continuousOn_const) continuousOn_const
      intro s hs
      have hd := (hHzz_deriv (γ s) u (hseg_im hz1 hz2 s hs)).continuousAt
      have hγc : Continuous γ := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      exact (hd.comp hγc.continuousAt).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => by rw [Set.uIcc_of_le zero_le_one] at hs; exact hf_deriv s hs)
      (hcont_g.intervalIntegrable_of_Icc zero_le_one)
    have hftc' : ∫ s in (0 : ℝ)..1, (kleinHzC c n₀ (γ s) u - kleinHzC c n₀ z₁ u) * (z₂ - z₁) =
        kleinHC c n₀ z₂ u - kleinHC c n₀ z₁ u - kleinHzC c n₀ z₁ u * (z₂ - z₁) := by
      rw [hftc]; dsimp only [γ]; simp; ring
    rw [← hftc']
    calc ‖∫ s in (0 : ℝ)..1, (kleinHzC c n₀ (γ s) u - kleinHzC c n₀ z₁ u) * (z₂ - z₁)‖
        ≤ ∫ s in (0 : ℝ)..1, ‖(kleinHzC c n₀ (γ s) u - kleinHzC c n₀ z₁ u) * (z₂ - z₁)‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ _ in (0 : ℝ)..1, (M₂ * ‖z₂ - z₁‖ ^ 2) := by
          refine intervalIntegral.integral_mono_on zero_le_one
            (hcont_g.norm.intervalIntegrable_of_Icc zero_le_one) intervalIntegrable_const fun s hs => ?_
          rw [norm_mul]
          have hγ_sub : ‖γ s - z₁‖ ≤ ‖z₂ - z₁‖ := by
            have : γ s - z₁ = (s : ℂ) * (z₂ - z₁) := by dsimp only [γ]; ring
            rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
            exact mul_le_of_le_one_left (norm_nonneg _) hs.2
          have h1 := le_trans (hHzC_lip (γ s) z₁ u (hseg_im hz1 hz2 s hs) hz1)
            (mul_le_mul_of_nonneg_left hγ_sub (le_of_lt hM2))
          have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg (z₂ - z₁))
          rw [sq]; linarith
      _ = M₂ * ‖z₂ - z₁‖ ^ 2 := by simp
  exact ⟨δ, M₀, M₁, M₂, hδ_pos, hM0, hM1, hM2, hK_diff, hHC_deriv, hHC_le, hHzC_le,
    hHC_lip, hHzC_lip, hHC_taylor⟩

/-! ## 2. Complex Picard contraction on the strip & real analyticity of `kleinQ` and `kleinP` -/

/-- Closed strip subspace of `C(KleinDom, ℂ)` with `|Im (u t)| ≤ δ`. -/
abbrev KleinStrip (δ : ℝ) : Type :=
  {u : C(KleinDom, ℂ) // ∀ t : KleinDom, |(u t).im| ≤ δ}

lemma isClosed_kleinStrip (δ : ℝ) :
    IsClosed {u : C(KleinDom, ℂ) | ∀ t : KleinDom, |(u t).im| ≤ δ} := by
  have heq : {u : C(KleinDom, ℂ) | ∀ t : KleinDom, |(u t).im| ≤ δ} =
      ⋂ t : KleinDom, {u : C(KleinDom, ℂ) | |(u t).im| ≤ δ} := by ext u; simp
  rw [heq]
  exact isClosed_iInter fun t =>
    isClosed_le (Complex.continuous_im.comp (continuous_eval_const t)).abs continuous_const

/-- **Main analyticity theorem:** For every `c ∈ (0, 1)` and `n₀ : ℕ`, there exists `a₁ > 0`
such that for all `a ∈ (0, a₁)`, `kleinQ c n₀ a`, `kleinR c n₀ a`, and `kleinP c n₀ a` are
globally real analytic (`AnalyticOnNhd ℝ ... Set.univ`)! -/
theorem klein_return_maps_analytic {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (n₀ : ℕ) :
    ∃ a₁ : ℝ, 0 < a₁ ∧ ∀ a : ℝ, 0 < a → a < a₁ →
      AnalyticOnNhd ℝ (kleinQ c n₀ a) Set.univ ∧
      AnalyticOnNhd ℝ (kleinR c n₀ a) Set.univ ∧
      AnalyticOnNhd ℝ (kleinP c n₀ a) Set.univ := by
  obtain ⟨δ, M₀, M₁, M₂, hδ_pos, hM0, hM1, hM2, hK_diff, hHC_deriv, hHC_le, hHzC_le,
    hHC_lip, hHzC_lip, hHC_taylor⟩ := kleinHC_strip_bounds hc0 hc1 n₀
  obtain ⟨_, M₁R, _, _, hM1R, _, _, _, hH_lipR, _⟩ := kleinH_uniform_bounds hc0 hc1 n₀
  set a₁ := min (min (δ / (8 * Real.pi * M₀)) (1 / (8 * Real.pi * M₁))) (1 / (8 * Real.pi * M₁R))
  have ha1_pos : 0 < a₁ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  refine ⟨a₁, ha1_pos, fun a ha ha_lt => ?_⟩
  have hρ := kleinRho_pos n₀ ha
  have hdev_strip : 4 * Real.pi * M₀ * a < δ / 2 := by
    have h1 : a < δ / (8 * Real.pi * M₀) := lt_of_lt_of_le ha_lt (le_trans (min_le_left _ _) (min_le_left _ _))
    have := (lt_div_iff₀ (by positivity : 0 < 8 * Real.pi * M₀)).mp h1
    linarith
  have hcontrC : 4 * Real.pi * M₁ * a < 1 / 2 := by
    have h1 : a < 1 / (8 * Real.pi * M₁) := lt_of_lt_of_le ha_lt (le_trans (min_le_left _ _) (min_le_right _ _))
    have := (lt_div_iff₀ (by positivity : 0 < 8 * Real.pi * M₁)).mp h1
    linarith
  have hcontrR : 4 * Real.pi * M₁R * a < 1 := by
    have h1 : a < 1 / (8 * Real.pi * M₁R) := lt_of_lt_of_le ha_lt (min_le_right _ _)
    have := (lt_div_iff₀ (by positivity : 0 < 8 * Real.pi * M₁R)).mp h1
    linarith
  have hopenK : IsOpen {z : ℂ | |z.im| < 2 * δ} :=
    isOpen_lt Complex.continuous_im.abs continuous_const
  have hK_an : AnalyticOnNhd ℂ (kleinKC c) {z : ℂ | |z.im| < 2 * δ} := hK_diff.analyticOnNhd hopenK
  have hF_an : AnalyticOnNhd ℂ kleinFC Set.univ :=
    kleinFC_differentiable.differentiableOn.analyticOnNhd isOpen_univ
  -- Helper: continuity of the complex RHS `s ↦ (a * (2ρ/D(ρ,s)) : ℂ) * kleinHC c n₀ (f s) (θ(ρ,s))`
  -- whenever `f : ℝ → ℂ` is continuous with `|(f s).im| ≤ δ`:
  have hW_cont : Continuous (fun s : ℝ => ((a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.mul (continuous_const.div
      (continuous_const.add (Real.continuous_sin.pow 2))
      (fun s => ne_of_gt (kleinD_pos hρ s))))
  have hθ_cont : Continuous (kleinTheta (kleinRho n₀ a)) :=
    continuous_const.mul (Real.continuous_arctan.comp (Real.continuous_sin.div_const _))
  have hHC_cont : ∀ {f : ℝ → ℂ}, Continuous f → (∀ s, |(f s).im| ≤ δ) →
      Continuous (fun s : ℝ => ((a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) : ℝ) : ℂ) *
        kleinHC c n₀ (f s) (kleinTheta (kleinRho n₀ a) s)) := by
    intro f hf hfim
    refine hW_cont.mul ?_
    unfold kleinHC
    have hF_c : Continuous (fun s => kleinFC (f s + (((kleinPrime n₀ + 1 : ℕ) : ℝ) * kleinTheta (kleinRho n₀ a) s : ℝ))) :=
      (continuous_iff_continuousAt.mpr fun w => (hF_an w (mem_univ _)).continuousAt).comp
        (hf.add (Complex.continuous_ofReal.comp (continuous_const.mul hθ_cont)))
    have hK_c : Continuous (fun s => kleinKC c (f s + ((kleinPrime n₀ : ℝ) * kleinTheta (kleinRho n₀ a) s : ℝ))) := by
      have hg : Continuous (fun s => f s + ((kleinPrime n₀ : ℝ) * kleinTheta (kleinRho n₀ a) s : ℝ)) :=
        hf.add (Complex.continuous_ofReal.comp (continuous_const.mul hθ_cont))
      rw [continuous_iff_continuousAt]
      intro s
      have him : |(f s + ((kleinPrime n₀ : ℝ) * kleinTheta (kleinRho n₀ a) s : ℝ)).im| < 2 * δ := by
        simp only [Complex.add_im, Complex.ofReal_im, add_zero]; linarith [hfim s]
      simpa [Function.comp_def] using
        (ContinuousAt.comp (f := fun s => f s + ((kleinPrime n₀ : ℝ) * kleinTheta (kleinRho n₀ a) s : ℝ))
          (g := kleinKC c) (hK_an _ him).continuousAt hg.continuousAt)
    exact hF_c.mul hK_c
  have hHzC_cont : ∀ {f : ℝ → ℂ}, Continuous f → (∀ s, |(f s).im| ≤ δ) →
      Continuous (fun s : ℝ => ((a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) : ℝ) : ℂ) *
        kleinHzC c n₀ (f s) (kleinTheta (kleinRho n₀ a) s)) := by
    intro f hf hfim
    refine hW_cont.mul ?_
    unfold kleinHzC
    have hg1 : Continuous (fun s => f s + (((kleinPrime n₀ + 1 : ℕ) : ℝ) * kleinTheta (kleinRho n₀ a) s : ℝ)) :=
      hf.add (Complex.continuous_ofReal.comp (continuous_const.mul hθ_cont))
    have hg2 : Continuous (fun s => f s + ((kleinPrime n₀ : ℝ) * kleinTheta (kleinRho n₀ a) s : ℝ)) :=
      hf.add (Complex.continuous_ofReal.comp (continuous_const.mul hθ_cont))
    have hF0_c : Continuous (fun s => kleinFC (f s + (((kleinPrime n₀ + 1 : ℕ) : ℝ) * kleinTheta (kleinRho n₀ a) s : ℝ))) :=
      (continuous_iff_continuousAt.mpr fun w => (hF_an w (mem_univ _)).continuousAt).comp hg1
    have hF1_c : Continuous (fun s => deriv kleinFC (f s + (((kleinPrime n₀ + 1 : ℕ) : ℝ) * kleinTheta (kleinRho n₀ a) s : ℝ))) :=
      (continuous_iff_continuousAt.mpr fun w => (hF_an.deriv w (mem_univ _)).continuousAt).comp hg1
    have hK0_c : Continuous (fun s => kleinKC c (f s + ((kleinPrime n₀ : ℝ) * kleinTheta (kleinRho n₀ a) s : ℝ))) := by
      rw [continuous_iff_continuousAt]; intro s
      have him : |(f s + ((kleinPrime n₀ : ℝ) * kleinTheta (kleinRho n₀ a) s : ℝ)).im| < 2 * δ := by
        simp only [Complex.add_im, Complex.ofReal_im, add_zero]; linarith [hfim s]
      simpa [Function.comp_def] using
        (ContinuousAt.comp (f := fun s => f s + ((kleinPrime n₀ : ℝ) * kleinTheta (kleinRho n₀ a) s : ℝ))
          (g := kleinKC c) (hK_an _ him).continuousAt hg2.continuousAt)
    have hK1_c : Continuous (fun s => deriv (kleinKC c) (f s + ((kleinPrime n₀ : ℝ) * kleinTheta (kleinRho n₀ a) s : ℝ))) := by
      rw [continuous_iff_continuousAt]; intro s
      have him : |(f s + ((kleinPrime n₀ : ℝ) * kleinTheta (kleinRho n₀ a) s : ℝ)).im| < 2 * δ := by
        simp only [Complex.add_im, Complex.ofReal_im, add_zero]; linarith [hfim s]
      simpa [Function.comp_def] using
        (ContinuousAt.comp (f := fun s => f s + ((kleinPrime n₀ : ℝ) * kleinTheta (kleinRho n₀ a) s : ℝ))
          (g := deriv (kleinKC c)) (hK_an.deriv _ him).continuousAt hg2.continuousAt)
    exact (hF1_c.mul hK0_c).add (hF0_c.mul hK1_c)
  -- Complete metric space on `KleinStrip δ`:
  have : CompleteSpace (KleinStrip δ) := (isClosed_kleinStrip δ).completeSpace_coe
  -- For every `z₀ : ℂ` with `|z₀.im| < δ / 2`, construct the unique complex fixed point `solC z₀ : KleinStrip δ`:
  have hex_solC : ∀ z₀ : ℂ, |z₀.im| < δ / 2 →
      ∃ u : KleinStrip δ, ∀ t : KleinDom,
        u.1 t = z₀ + ∫ s in (0 : ℝ)..(t : ℝ),
          ((a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) : ℝ) : ℂ) *
            kleinHC c n₀ (u.1 (kleinClamp s)) (kleinTheta (kleinRho n₀ a) s) := by
    intro z₀ hz₀
    let T : KleinStrip δ → KleinStrip δ := fun u =>
      ⟨{ toFun := fun t => z₀ + ∫ s in (0 : ℝ)..(t : ℝ),
            ((a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) : ℝ) : ℂ) *
              kleinHC c n₀ (u.1 (kleinClamp s)) (kleinTheta (kleinRho n₀ a) s)
         continuous_toFun := by
           have hc := hHC_cont (u.1.continuous.comp kleinClamp_continuous) (fun s => u.2 (kleinClamp s))
           exact continuous_const.add ((intervalIntegral.continuous_primitive
             (fun a₁ b₁ => hc.intervalIntegrable (μ := MeasureTheory.volume) a₁ b₁) 0).comp
               continuous_subtypeVal) },
       fun t => by
         have hc := hHC_cont (u.1.continuous.comp kleinClamp_continuous) (fun s => u.2 (kleinClamp s))
         have hnorm : ‖∫ s in (0 : ℝ)..(t : ℝ),
             ((a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) : ℝ) : ℂ) *
               kleinHC c n₀ (u.1 (kleinClamp s)) (kleinTheta (kleinRho n₀ a) s)‖ ≤ 4 * Real.pi * M₀ * a := by
           have hw_c : Continuous (fun s => (a * M₀) * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s)) :=
             continuous_const.mul (continuous_const.div (continuous_const.add (Real.continuous_sin.pow 2))
               (fun s => ne_of_gt (kleinD_pos hρ s)))
           calc ‖∫ s in (0 : ℝ)..(t : ℝ), _‖
               ≤ ∫ s in (0 : ℝ)..(t : ℝ),
                   ‖((a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) : ℝ) : ℂ) *
                     kleinHC c n₀ (u.1 (kleinClamp s)) (kleinTheta (kleinRho n₀ a) s)‖ :=
                 intervalIntegral.norm_integral_le_integral_norm t.2.1
             _ ≤ ∫ s in (0 : ℝ)..(t : ℝ), (a * M₀) * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) := by
                 refine intervalIntegral.integral_mono_on t.2.1
                   (hc.norm.intervalIntegrable (μ := MeasureTheory.volume) _ _)
                   (hw_c.intervalIntegrable (μ := MeasureTheory.volume) _ _) fun s _ => ?_
                 rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                   abs_of_nonneg (mul_nonneg (le_of_lt ha)
                     (div_nonneg (show 0 ≤ 2 * kleinRho n₀ a by positivity) (le_of_lt (kleinD_pos hρ s))))]
                 have h1 := mul_le_mul_of_nonneg_left
                   (hHC_le (u.1 (kleinClamp s)) (kleinTheta (kleinRho n₀ a) s) (u.2 (kleinClamp s)))
                   (mul_nonneg (le_of_lt ha)
                     (div_nonneg (show 0 ≤ 2 * kleinRho n₀ a by positivity) (le_of_lt (kleinD_pos hρ s))))
                 calc a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) * ‖kleinHC c n₀ _ _‖
                     ≤ a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) * M₀ := h1
                   _ = (a * M₀) * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) := by ring
             _ = (a * M₀) * ∫ s in (0 : ℝ)..(t : ℝ), (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) :=
                 intervalIntegral.integral_const_mul _ _
             _ ≤ (a * M₀) * (4 * Real.pi) :=
                 mul_le_mul_of_nonneg_left (integral_weight_le_four_pi hρ t.2) (by positivity)
             _ = 4 * Real.pi * M₀ * a := by ring
         set Ival := ∫ s in (0 : ℝ)..(t : ℝ),
             ((a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) : ℝ) : ℂ) *
               kleinHC c n₀ (u.1 (kleinClamp s)) (kleinTheta (kleinRho n₀ a) s)
         have him_le : |(z₀ + Ival).im| ≤ |z₀.im| + ‖Ival‖ := by
           rw [Complex.add_im]
           exact le_trans (abs_add_le _ _) (add_le_add_right (Complex.abs_im_le_norm _) _)
         change |(z₀ + Ival).im| ≤ δ
         linarith⟩
    set K : NNReal := ⟨4 * Real.pi * M₁ * a, by positivity⟩
    have hcw : ContractingWith K T := by
      refine ⟨by change 4 * Real.pi * M₁ * a < 1; linarith, LipschitzWith.of_dist_le_mul fun u₁ u₂ => ?_⟩
      change dist (T u₁).1 (T u₂).1 ≤ ↑K * dist u₁.1 u₂.1
      rw [dist_eq_norm]
      refine (ContinuousMap.norm_le _ (mul_nonneg K.2 dist_nonneg)).mpr fun t => ?_
      have hc1 := hHC_cont (u₁.1.continuous.comp kleinClamp_continuous) (fun s => u₁.2 (kleinClamp s))
      have hc2 := hHC_cont (u₂.1.continuous.comp kleinClamp_continuous) (fun s => u₂.2 (kleinClamp s))
      have hdiff : ((T u₁).1 - (T u₂).1) t = ∫ s in (0 : ℝ)..(t : ℝ),
          ((a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) : ℝ) : ℂ) *
            (kleinHC c n₀ (u₁.1 (kleinClamp s)) (kleinTheta (kleinRho n₀ a) s) -
             kleinHC c n₀ (u₂.1 (kleinClamp s)) (kleinTheta (kleinRho n₀ a) s)) := by
        change (z₀ + ∫ s in (0 : ℝ)..(t : ℝ), _) - (z₀ + ∫ s in (0 : ℝ)..(t : ℝ), _) = _
        rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
          (f := fun s => ((a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) : ℝ) : ℂ) *
            kleinHC c n₀ (u₁.1 (kleinClamp s)) (kleinTheta (kleinRho n₀ a) s))
          (g := fun s => ((a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) : ℝ) : ℂ) *
            kleinHC c n₀ (u₂.1 (kleinClamp s)) (kleinTheta (kleinRho n₀ a) s))
          (hc1.intervalIntegrable (μ := MeasureTheory.volume) _ _)
          (hc2.intervalIntegrable (μ := MeasureTheory.volume) _ _)]
        refine intervalIntegral.integral_congr fun s _ => by ring
      rw [hdiff]
      have hw_c : Continuous (fun s => (a * (M₁ * dist u₁.1 u₂.1)) * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s)) :=
        continuous_const.mul (continuous_const.div (continuous_const.add (Real.continuous_sin.pow 2))
          (fun s => ne_of_gt (kleinD_pos hρ s)))
      calc ‖∫ s in (0 : ℝ)..(t : ℝ), _‖
          ≤ ∫ s in (0 : ℝ)..(t : ℝ),
              ‖((a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) : ℝ) : ℂ) *
                (kleinHC c n₀ (u₁.1 (kleinClamp s)) (kleinTheta (kleinRho n₀ a) s) -
                 kleinHC c n₀ (u₂.1 (kleinClamp s)) (kleinTheta (kleinRho n₀ a) s))‖ :=
            intervalIntegral.norm_integral_le_integral_norm t.2.1
        _ ≤ ∫ s in (0 : ℝ)..(t : ℝ), (a * (M₁ * dist u₁.1 u₂.1)) * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) := by
            refine intervalIntegral.integral_mono_on t.2.1
              (((hc1.sub hc2).norm.congr (fun s => by
                simp only [Pi.sub_apply, Function.comp_apply]; congr 1; ring)).intervalIntegrable
                (μ := MeasureTheory.volume) _ _)
              (hw_c.intervalIntegrable (μ := MeasureTheory.volume) _ _) fun s _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (mul_nonneg (le_of_lt ha)
                (div_nonneg (show 0 ≤ 2 * kleinRho n₀ a by positivity) (le_of_lt (kleinD_pos hρ s))))]
            have hu_le : ‖u₁.1 (kleinClamp s) - u₂.1 (kleinClamp s)‖ ≤ dist u₁.1 u₂.1 := by
              have hd := ContinuousMap.dist_apply_le_dist (f := u₁.1) (g := u₂.1) (kleinClamp s)
              rwa [dist_eq_norm] at hd
            have h1 := le_trans (hHC_lip (u₁.1 (kleinClamp s)) (u₂.1 (kleinClamp s))
                (kleinTheta (kleinRho n₀ a) s) (u₁.2 (kleinClamp s)) (u₂.2 (kleinClamp s)))
              (mul_le_mul_of_nonneg_left hu_le (le_of_lt hM1))
            have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (le_of_lt ha)
              (div_nonneg (show 0 ≤ 2 * kleinRho n₀ a by positivity) (le_of_lt (kleinD_pos hρ s))))
            calc a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) * ‖kleinHC c n₀ _ _ - kleinHC c n₀ _ _‖
                ≤ a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) * (M₁ * dist u₁.1 u₂.1) := h2
              _ = (a * (M₁ * dist u₁.1 u₂.1)) * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) := by ring
        _ = (a * (M₁ * dist u₁.1 u₂.1)) * ∫ s in (0 : ℝ)..(t : ℝ), (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ (a * (M₁ * dist u₁.1 u₂.1)) * (4 * Real.pi) :=
            mul_le_mul_of_nonneg_left (integral_weight_le_four_pi hρ t.2) (by positivity)
        _ = ↑K * dist u₁.1 u₂.1 := by
            change (a * (M₁ * dist u₁.1 u₂.1)) * (4 * Real.pi) = (4 * Real.pi * M₁ * a) * dist u₁.1 u₂.1
            ring
    let u₀ : KleinStrip δ := ⟨ContinuousMap.const KleinDom z₀, fun _ => by simp; linarith⟩
    obtain ⟨u, hu, _, _⟩ := hcw.exists_fixedPoint u₀ (edist_ne_top _ _)
    exact ⟨u, fun t => (congrFun (congrArg (fun x : KleinStrip δ => (x.1 : KleinDom → ℂ)) hu) t).symm⟩
  -- Pick the canonical strip solution `solC z₀ : C(KleinDom, ℂ)` for `|z₀.im| < δ / 2`:
  let solC : ℂ → C(KleinDom, ℂ) := fun z₀ =>
    if hz : |z₀.im| < δ / 2 then (Classical.choose (hex_solC z₀ hz)).1
    else ContinuousMap.const KleinDom 0
  have hsolC_im : ∀ z₀, |z₀.im| < δ / 2 → ∀ t : KleinDom, |(solC z₀ t).im| ≤ δ := by
    intro z₀ hz t; dsimp only [solC]; rw [dite_eq_left_of_eq_true (eq_true hz)]; exact (Classical.choose (hex_solC z₀ hz)).2 t
  have hsolC_eq : ∀ z₀, |z₀.im| < δ / 2 → ∀ t : KleinDom,
      solC z₀ t = z₀ + ∫ s in (0 : ℝ)..(t : ℝ),
        ((a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) : ℝ) : ℂ) *
          kleinHC c n₀ (solC z₀ (kleinClamp s)) (kleinTheta (kleinRho n₀ a) s) := by
    intro z₀ hz t; dsimp only [solC]; rw [dite_eq_left_of_eq_true (eq_true hz)]; exact Classical.choose_spec (hex_solC z₀ hz) t
  -- Uniqueness / Lipschitz dependence of `solC` in `z₀`:
  have hsolC_lip : ∀ z₁ z₂ : ℂ, |z₁.im| < δ / 2 → |z₂.im| < δ / 2 →
      ‖solC z₁ - solC z₂‖ ≤ 2 * ‖z₁ - z₂‖ := by
    intro z₁ z₂ hz1 hz2
    have hle : ‖solC z₁ - solC z₂‖ ≤ ‖z₁ - z₂‖ + (4 * Real.pi * M₁ * a) * ‖solC z₁ - solC z₂‖ := by
      refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
      have hc1 := hHC_cont ((solC z₁).continuous.comp kleinClamp_continuous) (fun s => hsolC_im z₁ hz1 _)
      have hc2 := hHC_cont ((solC z₂).continuous.comp kleinClamp_continuous) (fun s => hsolC_im z₂ hz2 _)
      have hdiff : (solC z₁ - solC z₂) t = (z₁ - z₂) + ∫ s in (0 : ℝ)..(t : ℝ),
          ((a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) : ℝ) : ℂ) *
            (kleinHC c n₀ (solC z₁ (kleinClamp s)) (kleinTheta (kleinRho n₀ a) s) -
             kleinHC c n₀ (solC z₂ (kleinClamp s)) (kleinTheta (kleinRho n₀ a) s)) := by
        change solC z₁ t - solC z₂ t = _
        rw [hsolC_eq z₁ hz1 t, hsolC_eq z₂ hz2 t]
        have hsub := intervalIntegral.integral_sub
          (f := fun s => ((a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) : ℝ) : ℂ) *
            kleinHC c n₀ (solC z₁ (kleinClamp s)) (kleinTheta (kleinRho n₀ a) s))
          (g := fun s => ((a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) : ℝ) : ℂ) *
            kleinHC c n₀ (solC z₂ (kleinClamp s)) (kleinTheta (kleinRho n₀ a) s))
          (hc1.intervalIntegrable (μ := MeasureTheory.volume) 0 t.1)
          (hc2.intervalIntegrable (μ := MeasureTheory.volume) 0 t.1)
        have hcongr : ∫ s in (0 : ℝ)..(t : ℝ),
            (((a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) : ℝ) : ℂ) *
              kleinHC c n₀ (solC z₁ (kleinClamp s)) (kleinTheta (kleinRho n₀ a) s) -
             ((a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) : ℝ) : ℂ) *
              kleinHC c n₀ (solC z₂ (kleinClamp s)) (kleinTheta (kleinRho n₀ a) s)) =
            ∫ s in (0 : ℝ)..(t : ℝ),
              ((a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) : ℝ) : ℂ) *
                (kleinHC c n₀ (solC z₁ (kleinClamp s)) (kleinTheta (kleinRho n₀ a) s) -
                 kleinHC c n₀ (solC z₂ (kleinClamp s)) (kleinTheta (kleinRho n₀ a) s)) :=
          intervalIntegral.integral_congr fun s _ => by ring
        rw [← hcongr, hsub]; ring
      rw [hdiff]
      have hw_c : Continuous (fun s => (a * (M₁ * ‖solC z₁ - solC z₂‖)) *
          (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s)) :=
        continuous_const.mul (continuous_const.div (continuous_const.add (Real.continuous_sin.pow 2))
          (fun s => ne_of_gt (kleinD_pos hρ s)))
      have hint_le : ‖∫ s in (0 : ℝ)..(t : ℝ),
          ((a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) : ℝ) : ℂ) *
            (kleinHC c n₀ (solC z₁ (kleinClamp s)) (kleinTheta (kleinRho n₀ a) s) -
             kleinHC c n₀ (solC z₂ (kleinClamp s)) (kleinTheta (kleinRho n₀ a) s))‖ ≤
          (4 * Real.pi * M₁ * a) * ‖solC z₁ - solC z₂‖ := by
        calc ‖∫ s in (0 : ℝ)..(t : ℝ), _‖
            ≤ ∫ s in (0 : ℝ)..(t : ℝ),
                ‖((a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) : ℝ) : ℂ) *
                  (kleinHC c n₀ (solC z₁ (kleinClamp s)) (kleinTheta (kleinRho n₀ a) s) -
                   kleinHC c n₀ (solC z₂ (kleinClamp s)) (kleinTheta (kleinRho n₀ a) s))‖ :=
              intervalIntegral.norm_integral_le_integral_norm t.2.1
          _ ≤ ∫ s in (0 : ℝ)..(t : ℝ), (a * (M₁ * ‖solC z₁ - solC z₂‖)) *
                (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) := by
              refine intervalIntegral.integral_mono_on t.2.1
                (((hc1.sub hc2).norm.congr (fun s => by
                  simp only [Pi.sub_apply, Function.comp_apply]; congr 1; ring)).intervalIntegrable
                  (μ := MeasureTheory.volume) _ _)
                (hw_c.intervalIntegrable (μ := MeasureTheory.volume) _ _) fun s _ => ?_
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (mul_nonneg (le_of_lt ha)
                  (div_nonneg (show 0 ≤ 2 * kleinRho n₀ a by positivity) (le_of_lt (kleinD_pos hρ s))))]
              have hu_le : ‖solC z₁ (kleinClamp s) - solC z₂ (kleinClamp s)‖ ≤ ‖solC z₁ - solC z₂‖ :=
                ContinuousMap.norm_coe_le_norm (solC z₁ - solC z₂) (kleinClamp s)
              have h1 := le_trans (hHC_lip (solC z₁ (kleinClamp s)) (solC z₂ (kleinClamp s))
                  (kleinTheta (kleinRho n₀ a) s) (hsolC_im z₁ hz1 (kleinClamp s)) (hsolC_im z₂ hz2 (kleinClamp s)))
                (mul_le_mul_of_nonneg_left hu_le (le_of_lt hM1))
              have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (le_of_lt ha)
                (div_nonneg (show 0 ≤ 2 * kleinRho n₀ a by positivity) (le_of_lt (kleinD_pos hρ s))))
              calc a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) * ‖kleinHC c n₀ _ _ - kleinHC c n₀ _ _‖
                  ≤ a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) * (M₁ * ‖solC z₁ - solC z₂‖) := h2
                _ = (a * (M₁ * ‖solC z₁ - solC z₂‖)) * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) := by ring
          _ = (a * (M₁ * ‖solC z₁ - solC z₂‖)) *
                ∫ s in (0 : ℝ)..(t : ℝ), (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) :=
              intervalIntegral.integral_const_mul _ _
          _ ≤ (a * (M₁ * ‖solC z₁ - solC z₂‖)) * (4 * Real.pi) :=
              mul_le_mul_of_nonneg_left (integral_weight_le_four_pi hρ t.2) (by positivity)
          _ = (4 * Real.pi * M₁ * a) * ‖solC z₁ - solC z₂‖ := by ring
      exact le_trans (norm_add_le _ _) (add_le_add_right hint_le _)
    have h1 : (1 - 4 * Real.pi * M₁ * a) * ‖solC z₁ - solC z₂‖ ≤ ‖z₁ - z₂‖ := by
      have : (1 - 4 * Real.pi * M₁ * a) * ‖solC z₁ - solC z₂‖ =
          ‖solC z₁ - solC z₂‖ - (4 * Real.pi * M₁ * a) * ‖solC z₁ - solC z₂‖ := by ring
      linarith
    have h2 : (1 / 2 : ℝ) * ‖solC z₁ - solC z₂‖ ≤ (1 - 4 * Real.pi * M₁ * a) * ‖solC z₁ - solC z₂‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    linarith
  -- Step 3: On real inputs `x₀ : ℝ`, `solC (x₀ : ℂ) t = (kleinSol c n₀ a x₀ t.1 : ℂ)`:
  have hsolC_real : ∀ (x₀ : ℝ) (t : KleinDom), solC (x₀ : ℂ) t = (kleinSol c n₀ a x₀ t.1 : ℂ) := by
    intro x₀
    have hsolR := kleinSol_spec hc0 hc1 n₀ ha hM1R hH_lipR hcontrR x₀
    have hx₀_im : |(x₀ : ℂ).im| < δ / 2 := by simp; linarith
    let uR : C(KleinDom, ℂ) :=
      { toFun := fun t => (kleinSol c n₀ a x₀ t.1 : ℂ)
        continuous_toFun := Complex.continuous_ofReal.comp (hsolR.1.comp continuous_subtypeVal) }
    have huR_eq : ∀ t : KleinDom, uR t = (x₀ : ℂ) + ∫ s in (0 : ℝ)..(t : ℝ),
        ((a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) : ℝ) : ℂ) *
          kleinHC c n₀ (uR (kleinClamp s)) (kleinTheta (kleinRho n₀ a) s) := by
      intro t
      change (kleinSol c n₀ a x₀ t.1 : ℂ) = _
      rw [hsolR.2.2.1 t.1 t.2, Complex.ofReal_add]
      congr 1
      have hreal_int : ((∫ s in (0 : ℝ)..(t : ℝ), kleinAngularRHS c n₀ a s (kleinSol c n₀ a x₀ s) : ℝ) : ℂ) =
          ∫ s in (0 : ℝ)..(t : ℝ), ((kleinAngularRHS c n₀ a s (kleinSol c n₀ a x₀ s) : ℝ) : ℂ) :=
        (Complex.ofRealCLM.intervalIntegral_comp_comm
          ((kleinAngularRHS_continuous_comp hc0 hc1 n₀ ha hsolR.1).intervalIntegrable
            (μ := MeasureTheory.volume) _ _)).symm
      rw [hreal_int]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le t.2.1] at hs
      have hs2 : s ∈ Icc (0 : ℝ) (2 * Real.pi) := ⟨hs.1, le_trans hs.2 t.2.2⟩
      have hcl : (kleinClamp s).1 = s := kleinClamp_eq_of_mem hs2
      change ((kleinAngularRHS c n₀ a s (kleinSol c n₀ a x₀ s) : ℝ) : ℂ) =
          ((a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) : ℝ) : ℂ) *
            kleinHC c n₀ ((kleinSol c n₀ a x₀ (kleinClamp s).1 : ℝ) : ℂ) (kleinTheta (kleinRho n₀ a) s)
      unfold kleinAngularRHS
      dsimp only
      rw [hcl, kleinHC_real, Complex.ofReal_mul]
    -- Show `‖solC (x₀ : ℂ) - uR‖ ≤ (4π M₁ a) * ‖solC (x₀ : ℂ) - uR‖`, hence `solC (x₀ : ℂ) = uR`!
    have hnorm0 : ‖solC (x₀ : ℂ) - uR‖ ≤ (4 * Real.pi * M₁ * a) * ‖solC (x₀ : ℂ) - uR‖ := by
      refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
      have hc1 := hHC_cont ((solC (x₀ : ℂ)).continuous.comp kleinClamp_continuous) (fun s => hsolC_im _ hx₀_im _)
      have hc2 := hHC_cont (uR.continuous.comp kleinClamp_continuous) (fun s => by simp [uR]; linarith)
      have hdiff : (solC (x₀ : ℂ) - uR) t = ∫ s in (0 : ℝ)..(t : ℝ),
          ((a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) : ℝ) : ℂ) *
            (kleinHC c n₀ (solC (x₀ : ℂ) (kleinClamp s)) (kleinTheta (kleinRho n₀ a) s) -
             kleinHC c n₀ (uR (kleinClamp s)) (kleinTheta (kleinRho n₀ a) s)) := by
        change solC (x₀ : ℂ) t - uR t = _
        rw [hsolC_eq (x₀ : ℂ) hx₀_im t, huR_eq t, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
          (f := fun s => ((a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) : ℝ) : ℂ) *
            kleinHC c n₀ (solC (x₀ : ℂ) (kleinClamp s)) (kleinTheta (kleinRho n₀ a) s))
          (g := fun s => ((a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) : ℝ) : ℂ) *
            kleinHC c n₀ (uR (kleinClamp s)) (kleinTheta (kleinRho n₀ a) s))
          (hc1.intervalIntegrable (μ := MeasureTheory.volume) _ _)
          (hc2.intervalIntegrable (μ := MeasureTheory.volume) _ _)]
        refine intervalIntegral.integral_congr fun s _ => by ring
      rw [hdiff]
      have hw_c : Continuous (fun s => (a * (M₁ * ‖solC (x₀ : ℂ) - uR‖)) *
          (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s)) :=
        continuous_const.mul (continuous_const.div (continuous_const.add (Real.continuous_sin.pow 2))
          (fun s => ne_of_gt (kleinD_pos hρ s)))
      calc ‖∫ s in (0 : ℝ)..(t : ℝ), _‖
          ≤ ∫ s in (0 : ℝ)..(t : ℝ),
              ‖((a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) : ℝ) : ℂ) *
                (kleinHC c n₀ (solC (x₀ : ℂ) (kleinClamp s)) (kleinTheta (kleinRho n₀ a) s) -
                 kleinHC c n₀ (uR (kleinClamp s)) (kleinTheta (kleinRho n₀ a) s))‖ :=
            intervalIntegral.norm_integral_le_integral_norm t.2.1
        _ ≤ ∫ s in (0 : ℝ)..(t : ℝ), (a * (M₁ * ‖solC (x₀ : ℂ) - uR‖)) *
              (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) := by
            refine intervalIntegral.integral_mono_on t.2.1
              (((hc1.sub hc2).norm.congr (fun s => by
                simp only [Pi.sub_apply, Function.comp_apply]; congr 1; ring)).intervalIntegrable
                (μ := MeasureTheory.volume) _ _)
              (hw_c.intervalIntegrable (μ := MeasureTheory.volume) _ _) fun s _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (mul_nonneg (le_of_lt ha)
                (div_nonneg (show 0 ≤ 2 * kleinRho n₀ a by positivity) (le_of_lt (kleinD_pos hρ s))))]
            have hu_le : ‖solC (x₀ : ℂ) (kleinClamp s) - uR (kleinClamp s)‖ ≤ ‖solC (x₀ : ℂ) - uR‖ :=
              ContinuousMap.norm_coe_le_norm (solC (x₀ : ℂ) - uR) (kleinClamp s)
            have h1 := le_trans (hHC_lip (solC (x₀ : ℂ) (kleinClamp s)) (uR (kleinClamp s))
                (kleinTheta (kleinRho n₀ a) s) (hsolC_im (x₀ : ℂ) hx₀_im (kleinClamp s))
                (by simp [uR]; linarith))
              (mul_le_mul_of_nonneg_left hu_le (le_of_lt hM1))
            have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (le_of_lt ha)
              (div_nonneg (show 0 ≤ 2 * kleinRho n₀ a by positivity) (le_of_lt (kleinD_pos hρ s))))
            calc a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) * ‖kleinHC c n₀ _ _ - kleinHC c n₀ _ _‖
                ≤ a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) * (M₁ * ‖solC (x₀ : ℂ) - uR‖) := h2
              _ = (a * (M₁ * ‖solC (x₀ : ℂ) - uR‖)) * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) := by ring
        _ = (a * (M₁ * ‖solC (x₀ : ℂ) - uR‖)) *
              ∫ s in (0 : ℝ)..(t : ℝ), (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ (a * (M₁ * ‖solC (x₀ : ℂ) - uR‖)) * (4 * Real.pi) :=
            mul_le_mul_of_nonneg_left (integral_weight_le_four_pi hρ t.2) (by positivity)
        _ = (4 * Real.pi * M₁ * a) * ‖solC (x₀ : ℂ) - uR‖ := by ring
    have hzero : ‖solC (x₀ : ℂ) - uR‖ = 0 := by
      have h1 : (1 - 4 * Real.pi * M₁ * a) * ‖solC (x₀ : ℂ) - uR‖ ≤ 0 := by
        have : (1 - 4 * Real.pi * M₁ * a) * ‖solC (x₀ : ℂ) - uR‖ =
            ‖solC (x₀ : ℂ) - uR‖ - (4 * Real.pi * M₁ * a) * ‖solC (x₀ : ℂ) - uR‖ := by ring
        linarith
      have h2 : 0 ≤ (1 - 4 * Real.pi * M₁ * a) * ‖solC (x₀ : ℂ) - uR‖ :=
        mul_nonneg (by linarith) (norm_nonneg _)
      have h3 : (1 - 4 * Real.pi * M₁ * a) * ‖solC (x₀ : ℂ) - uR‖ = 0 := le_antisymm h1 h2
      exact (mul_eq_zero.mp h3).resolve_left (by linarith)
    have heq : solC (x₀ : ℂ) = uR := sub_eq_zero.mp (norm_eq_zero.mp hzero)
    intro t
    exact congrFun (congrArg DFunLike.coe heq) t
  -- Step 4: Complex differentiability `DifferentiableOn ℂ (fun w => solC w t) {|Im w| < δ / 2}`!
  have hsolC_holo : ∀ t : KleinDom,
      DifferentiableOn ℂ (fun w : ℂ => solC w t) {w : ℂ | |w.im| < δ / 2} := by
    intro t z₀ hz₀
    -- Linear variational contraction on `C(KleinDom, ℂ)` at `z₀`:
    let Vop : C(KleinDom, ℂ) → C(KleinDom, ℂ) := fun v =>
      { toFun := fun r => 1 + ∫ s in (0 : ℝ)..(r : ℝ),
          ((a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) : ℝ) : ℂ) *
            kleinHzC c n₀ (solC z₀ (kleinClamp s)) (kleinTheta (kleinRho n₀ a) s) * v (kleinClamp s)
        continuous_toFun := by
          have hc := (hHzC_cont ((solC z₀).continuous.comp kleinClamp_continuous) (fun s => hsolC_im z₀ hz₀ _)).mul
            (v.continuous.comp kleinClamp_continuous)
          exact continuous_const.add ((intervalIntegral.continuous_primitive
            (fun a₁ b₁ => hc.intervalIntegrable (μ := MeasureTheory.volume) a₁ b₁) 0).comp
              continuous_subtypeVal) }
    set K : NNReal := ⟨4 * Real.pi * M₁ * a, by positivity⟩
    have hV_cw : ContractingWith K Vop := by
      refine ⟨by change 4 * Real.pi * M₁ * a < 1; linarith, LipschitzWith.of_dist_le_mul fun v₁ v₂ => ?_⟩
      rw [dist_eq_norm]
      refine (ContinuousMap.norm_le _ (mul_nonneg K.2 dist_nonneg)).mpr fun r => ?_
      have hHzc := hHzC_cont ((solC z₀).continuous.comp kleinClamp_continuous) (fun s => hsolC_im z₀ hz₀ _)
      have hc1 := hHzc.mul (v₁.continuous.comp kleinClamp_continuous)
      have hc2 := hHzc.mul (v₂.continuous.comp kleinClamp_continuous)
      have hdiff : (Vop v₁ - Vop v₂) r = ∫ s in (0 : ℝ)..(r : ℝ),
          ((a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) : ℝ) : ℂ) *
            kleinHzC c n₀ (solC z₀ (kleinClamp s)) (kleinTheta (kleinRho n₀ a) s) *
              (v₁ (kleinClamp s) - v₂ (kleinClamp s)) := by
        change (1 + ∫ s in (0 : ℝ)..(r : ℝ),
            ((a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) : ℝ) : ℂ) *
              kleinHzC c n₀ (solC z₀ (kleinClamp s)) (kleinTheta (kleinRho n₀ a) s) * v₁ (kleinClamp s)) -
          (1 + ∫ s in (0 : ℝ)..(r : ℝ),
            ((a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) : ℝ) : ℂ) *
              kleinHzC c n₀ (solC z₀ (kleinClamp s)) (kleinTheta (kleinRho n₀ a) s) * v₂ (kleinClamp s)) = _
        rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
          (f := fun s => ((a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) : ℝ) : ℂ) *
            kleinHzC c n₀ (solC z₀ (kleinClamp s)) (kleinTheta (kleinRho n₀ a) s) * v₁ (kleinClamp s))
          (g := fun s => ((a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) : ℝ) : ℂ) *
            kleinHzC c n₀ (solC z₀ (kleinClamp s)) (kleinTheta (kleinRho n₀ a) s) * v₂ (kleinClamp s))
          (hc1.intervalIntegrable (μ := MeasureTheory.volume) _ _)
          (hc2.intervalIntegrable (μ := MeasureTheory.volume) _ _)]
        refine intervalIntegral.integral_congr fun s _ => by ring
      rw [hdiff]
      have hw_c : Continuous (fun s => (a * (M₁ * dist v₁ v₂)) * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s)) :=
        continuous_const.mul (continuous_const.div (continuous_const.add (Real.continuous_sin.pow 2))
          (fun s => ne_of_gt (kleinD_pos hρ s)))
      calc ‖∫ s in (0 : ℝ)..(r : ℝ), _‖
          ≤ ∫ s in (0 : ℝ)..(r : ℝ),
              ‖((a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) : ℝ) : ℂ) *
                kleinHzC c n₀ (solC z₀ (kleinClamp s)) (kleinTheta (kleinRho n₀ a) s) *
                  (v₁ (kleinClamp s) - v₂ (kleinClamp s))‖ :=
            intervalIntegral.norm_integral_le_integral_norm r.2.1
        _ ≤ ∫ s in (0 : ℝ)..(r : ℝ), (a * (M₁ * dist v₁ v₂)) * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) := by
            refine intervalIntegral.integral_mono_on r.2.1
              (((hc1.sub hc2).norm.congr (fun s => by
                simp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply]; congr 1; ring)).intervalIntegrable
                (μ := MeasureTheory.volume) _ _)
              (hw_c.intervalIntegrable (μ := MeasureTheory.volume) _ _) fun s _ => ?_
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (mul_nonneg (le_of_lt ha)
                (div_nonneg (show 0 ≤ 2 * kleinRho n₀ a by positivity) (le_of_lt (kleinD_pos hρ s))))]
            have hv_le : ‖v₁ (kleinClamp s) - v₂ (kleinClamp s)‖ ≤ dist v₁ v₂ := by
              have hd := ContinuousMap.dist_apply_le_dist (f := v₁) (g := v₂) (kleinClamp s)
              rwa [dist_eq_norm] at hd
            have h1 := mul_le_mul (hHzC_le (solC z₀ (kleinClamp s)) (kleinTheta (kleinRho n₀ a) s)
                (hsolC_im z₀ hz₀ (kleinClamp s))) hv_le (norm_nonneg _) (le_of_lt hM1)
            have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (le_of_lt ha)
              (div_nonneg (show 0 ≤ 2 * kleinRho n₀ a by positivity) (le_of_lt (kleinD_pos hρ s))))
            calc a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) * ‖kleinHzC c n₀ _ _‖ * ‖v₁ _ - v₂ _‖
                = a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) * (‖kleinHzC c n₀ _ _‖ * ‖v₁ _ - v₂ _‖) := by ring
              _ ≤ a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) * (M₁ * dist v₁ v₂) := h2
              _ = (a * (M₁ * dist v₁ v₂)) * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) := by ring
        _ = (a * (M₁ * dist v₁ v₂)) * ∫ s in (0 : ℝ)..(r : ℝ), (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ (a * (M₁ * dist v₁ v₂)) * (4 * Real.pi) :=
            mul_le_mul_of_nonneg_left (integral_weight_le_four_pi hρ r.2) (by positivity)
        _ = ↑K * dist v₁ v₂ := by
            change (a * (M₁ * dist v₁ v₂)) * (4 * Real.pi) = (4 * Real.pi * M₁ * a) * dist v₁ v₂
            ring
    obtain ⟨v, hv_fix, _, _⟩ := hV_cw.exists_fixedPoint (ContinuousMap.const KleinDom 1) (edist_ne_top _ _)
    have hv_eq : ∀ r : KleinDom, v r = 1 + ∫ s in (0 : ℝ)..(r : ℝ),
        ((a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) : ℝ) : ℂ) *
          kleinHzC c n₀ (solC z₀ (kleinClamp s)) (kleinTheta (kleinRho n₀ a) s) * v (kleinClamp s) :=
      fun r => (congrFun (congrArg DFunLike.coe hv_fix) r).symm
    -- Show `HasDerivAt (fun w : ℂ => solC w t) (v t) z₀` via `O(‖h‖²)` Taylor estimate!
    have hderiv : HasDerivAt (fun w : ℂ => solC w t) (v t) z₀ := by
      rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
      intro ε hε
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
      set r₀ := min (δ / 2 - |z₀.im|) (ε / (32 * Real.pi * a * M₂ + 1))
      have hr₀ : 0 < r₀ := lt_min (by linarith [show |z₀.im| < δ / 2 from hz₀]) (by positivity)
      refine ⟨r₀, hr₀, fun h hh hne => ?_⟩
      rw [dist_zero_right] at hh
      have hzh : |(z₀ + h).im| < δ / 2 := by
        rw [Complex.add_im]
        have h1 := le_trans (abs_add_le z₀.im h.im) (add_le_add_right (Complex.abs_im_le_norm h) _)
        have h2 : ‖h‖ < δ / 2 - |z₀.im| := lt_of_lt_of_le hh (min_le_left _ _)
        linarith
      let q : C(KleinDom, ℂ) :=
        { toFun := fun r => (solC (z₀ + h) r - solC z₀ r) / h - v r
          continuous_toFun := (((solC (z₀ + h)).continuous.sub (solC z₀).continuous).div_const h).sub v.continuous }
      have hq_le : ‖q‖ ≤ (4 * Real.pi * M₁ * a) * ‖q‖ + 16 * Real.pi * a * M₂ * ‖h‖ := by
        refine (ContinuousMap.norm_le _ (by positivity)).mpr fun r => ?_
        have hch := hHC_cont ((solC (z₀ + h)).continuous.comp kleinClamp_continuous) (fun s => hsolC_im _ hzh _)
        have hc0 := hHC_cont ((solC z₀).continuous.comp kleinClamp_continuous) (fun s => hsolC_im _ hz₀ _)
        have hcv := (hHzC_cont ((solC z₀).continuous.comp kleinClamp_continuous) (fun s => hsolC_im _ hz₀ _)).mul
          (v.continuous.comp kleinClamp_continuous)
        have hq_int : q r = ∫ s in (0 : ℝ)..(r : ℝ),
            (((a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) : ℝ) : ℂ) *
              (kleinHC c n₀ (solC (z₀ + h) (kleinClamp s)) (kleinTheta (kleinRho n₀ a) s) -
               kleinHC c n₀ (solC z₀ (kleinClamp s)) (kleinTheta (kleinRho n₀ a) s)) / h -
             ((a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) : ℝ) : ℂ) *
              kleinHzC c n₀ (solC z₀ (kleinClamp s)) (kleinTheta (kleinRho n₀ a) s) * v (kleinClamp s)) := by
          change (solC (z₀ + h) r - solC z₀ r) / h - v r = _
          rw [hsolC_eq (z₀ + h) hzh r, hsolC_eq z₀ hz₀ r, hv_eq r]
          have hne0 : h ≠ 0 := Set.mem_compl_singleton_iff.mp hne
          have h1 : ((z₀ + h + ∫ s in (0 : ℝ)..(r : ℝ),
                ((a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) : ℝ) : ℂ) *
                  kleinHC c n₀ (solC (z₀ + h) (kleinClamp s)) (kleinTheta (kleinRho n₀ a) s)) -
              (z₀ + ∫ s in (0 : ℝ)..(r : ℝ),
                ((a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) : ℝ) : ℂ) *
                  kleinHC c n₀ (solC z₀ (kleinClamp s)) (kleinTheta (kleinRho n₀ a) s))) / h -
              (1 + ∫ s in (0 : ℝ)..(r : ℝ),
                ((a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) : ℝ) : ℂ) *
                  kleinHzC c n₀ (solC z₀ (kleinClamp s)) (kleinTheta (kleinRho n₀ a) s) * v (kleinClamp s)) =
              ((∫ s in (0 : ℝ)..(r : ℝ),
                ((a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) : ℝ) : ℂ) *
                  kleinHC c n₀ (solC (z₀ + h) (kleinClamp s)) (kleinTheta (kleinRho n₀ a) s)) -
               ∫ s in (0 : ℝ)..(r : ℝ),
                ((a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) : ℝ) : ℂ) *
                  kleinHC c n₀ (solC z₀ (kleinClamp s)) (kleinTheta (kleinRho n₀ a) s)) / h -
              ∫ s in (0 : ℝ)..(r : ℝ),
                ((a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) : ℝ) : ℂ) *
                  kleinHzC c n₀ (solC z₀ (kleinClamp s)) (kleinTheta (kleinRho n₀ a) s) * v (kleinClamp s) := by
            field_simp [hne0]; ring
          have hsub1 := intervalIntegral.integral_sub
            (f := fun s => ((a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) : ℝ) : ℂ) *
              kleinHC c n₀ (solC (z₀ + h) (kleinClamp s)) (kleinTheta (kleinRho n₀ a) s))
            (g := fun s => ((a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) : ℝ) : ℂ) *
              kleinHC c n₀ (solC z₀ (kleinClamp s)) (kleinTheta (kleinRho n₀ a) s))
            (hch.intervalIntegrable (μ := MeasureTheory.volume) 0 r.1)
            (hc0.intervalIntegrable (μ := MeasureTheory.volume) 0 r.1)
          have hsub2 := intervalIntegral.integral_sub
            (f := fun s => (((a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) : ℝ) : ℂ) *
                kleinHC c n₀ (solC (z₀ + h) (kleinClamp s)) (kleinTheta (kleinRho n₀ a) s) -
              ((a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) : ℝ) : ℂ) *
                kleinHC c n₀ (solC z₀ (kleinClamp s)) (kleinTheta (kleinRho n₀ a) s)) / h)
            (g := fun s => ((a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) : ℝ) : ℂ) *
              kleinHzC c n₀ (solC z₀ (kleinClamp s)) (kleinTheta (kleinRho n₀ a) s) * v (kleinClamp s))
            (((hch.sub hc0).div_const h).intervalIntegrable (μ := MeasureTheory.volume) 0 r.1)
            (hcv.intervalIntegrable (μ := MeasureTheory.volume) 0 r.1)
          rw [h1, ← hsub1, ← intervalIntegral.integral_div, ← hsub2]
          refine intervalIntegral.integral_congr fun s _ => by ring
        rw [hq_int]
        have hw_c : Continuous (fun s => (a * (M₁ * ‖q‖ + 4 * M₂ * ‖h‖)) *
            (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s)) :=
          continuous_const.mul (continuous_const.div (continuous_const.add (Real.continuous_sin.pow 2))
            (fun s => ne_of_gt (kleinD_pos hρ s)))
        calc ‖∫ s in (0 : ℝ)..(r : ℝ), _‖
            ≤ ∫ s in (0 : ℝ)..(r : ℝ),
                ‖((a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) : ℝ) : ℂ) *
                  (kleinHC c n₀ (solC (z₀ + h) (kleinClamp s)) (kleinTheta (kleinRho n₀ a) s) -
                   kleinHC c n₀ (solC z₀ (kleinClamp s)) (kleinTheta (kleinRho n₀ a) s)) / h -
                 ((a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) : ℝ) : ℂ) *
                  kleinHzC c n₀ (solC z₀ (kleinClamp s)) (kleinTheta (kleinRho n₀ a) s) * v (kleinClamp s)‖ :=
              intervalIntegral.norm_integral_le_integral_norm r.2.1
          _ ≤ ∫ s in (0 : ℝ)..(r : ℝ), (a * (M₁ * ‖q‖ + 4 * M₂ * ‖h‖)) *
                (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) := by
              refine intervalIntegral.integral_mono_on r.2.1
                (((((hch.sub hc0).div_const h).sub hcv).norm.congr (fun s => by
                  simp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply]
                  congr 1; ring)).intervalIntegrable (μ := MeasureTheory.volume) _ _)
                (hw_c.intervalIntegrable (μ := MeasureTheory.volume) _ _) fun s _ => ?_
              set w1 := solC z₀ (kleinClamp s)
              set w2 := solC (z₀ + h) (kleinClamp s)
              set u := kleinTheta (kleinRho n₀ a) s
              have hfact : ((a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) : ℝ) : ℂ) *
                  (kleinHC c n₀ w2 u - kleinHC c n₀ w1 u) / h -
                ((a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) : ℝ) : ℂ) *
                  kleinHzC c n₀ w1 u * v (kleinClamp s) =
                ((a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) : ℝ) : ℂ) *
                  (kleinHzC c n₀ w1 u * ((w2 - w1) / h - v (kleinClamp s)) +
                   (kleinHC c n₀ w2 u - kleinHC c n₀ w1 u - kleinHzC c n₀ w1 u * (w2 - w1)) / h) := by
                field_simp [hne]; ring
              rw [hfact, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (mul_nonneg (le_of_lt ha)
                  (div_nonneg (show 0 ≤ 2 * kleinRho n₀ a by positivity) (le_of_lt (kleinD_pos hρ s))))]
              have hw_diff : ‖w2 - w1‖ ≤ 2 * ‖h‖ := by
                have h1 := ContinuousMap.norm_coe_le_norm (solC (z₀ + h) - solC z₀) (kleinClamp s)
                have h2 := hsolC_lip (z₀ + h) z₀ hzh hz₀
                rw [add_sub_cancel_left] at h2
                exact le_trans h1 h2
              have hq_s : ‖(w2 - w1) / h - v (kleinClamp s)‖ ≤ ‖q‖ :=
                ContinuousMap.norm_coe_le_norm q (kleinClamp s)
              have htay : ‖(kleinHC c n₀ w2 u - kleinHC c n₀ w1 u - kleinHzC c n₀ w1 u * (w2 - w1)) / h‖ ≤
                  4 * M₂ * ‖h‖ := by
                rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hne)]
                have h1 := hHC_taylor w1 w2 u (hsolC_im z₀ hz₀ _) (hsolC_im (z₀ + h) hzh _)
                have h2 : ‖w2 - w1‖ ^ 2 ≤ (2 * ‖h‖) ^ 2 := by
                  exact sq_le_sq' (by linarith [norm_nonneg (w2 - w1), norm_nonneg h]) hw_diff
                nlinarith [hM2, norm_nonneg h]
              have hinner : ‖kleinHzC c n₀ w1 u * ((w2 - w1) / h - v (kleinClamp s)) +
                  (kleinHC c n₀ w2 u - kleinHC c n₀ w1 u - kleinHzC c n₀ w1 u * (w2 - w1)) / h‖ ≤
                  M₁ * ‖q‖ + 4 * M₂ * ‖h‖ := by
                have ht := norm_add_le
                  (kleinHzC c n₀ w1 u * ((w2 - w1) / h - v (kleinClamp s)))
                  ((kleinHC c n₀ w2 u - kleinHC c n₀ w1 u - kleinHzC c n₀ w1 u * (w2 - w1)) / h)
                rw [norm_mul] at ht
                have hb1 := mul_le_mul (hHzC_le w1 u (hsolC_im z₀ hz₀ _)) hq_s (norm_nonneg _) (le_of_lt hM1)
                linarith
              have h2 := mul_le_mul_of_nonneg_left hinner (mul_nonneg (le_of_lt ha)
                (div_nonneg (show 0 ≤ 2 * kleinRho n₀ a by positivity) (le_of_lt (kleinD_pos hρ s))))
              calc a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) * ‖_‖
                  ≤ a * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) * (M₁ * ‖q‖ + 4 * M₂ * ‖h‖) := h2
                _ = (a * (M₁ * ‖q‖ + 4 * M₂ * ‖h‖)) * (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) := by ring
          _ = (a * (M₁ * ‖q‖ + 4 * M₂ * ‖h‖)) *
                ∫ s in (0 : ℝ)..(r : ℝ), (2 * kleinRho n₀ a / kleinD (kleinRho n₀ a) s) :=
              intervalIntegral.integral_const_mul _ _
          _ ≤ (a * (M₁ * ‖q‖ + 4 * M₂ * ‖h‖)) * (4 * Real.pi) :=
              mul_le_mul_of_nonneg_left (integral_weight_le_four_pi hρ r.2) (by positivity)
          _ = (4 * Real.pi * M₁ * a) * ‖q‖ + 16 * Real.pi * a * M₂ * ‖h‖ := by ring
      have hq_bound : ‖q‖ ≤ 32 * Real.pi * a * M₂ * ‖h‖ := by
        have h1 : (1 - 4 * Real.pi * M₁ * a) * ‖q‖ ≤ 16 * Real.pi * a * M₂ * ‖h‖ := by
          have : (1 - 4 * Real.pi * M₁ * a) * ‖q‖ = ‖q‖ - (4 * Real.pi * M₁ * a) * ‖q‖ := by ring
          linarith
        have h2 : (1 / 2 : ℝ) * ‖q‖ ≤ (1 - 4 * Real.pi * M₁ * a) * ‖q‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg q)
        linarith
      rw [dist_eq_norm]
      have hsmul : h⁻¹ • (solC (z₀ + h) t - solC z₀ t) - v t = q t := by
        dsimp only [q]; rw [smul_eq_mul, inv_mul_eq_div]; rfl
      rw [hsmul]
      have hqt : ‖q t‖ ≤ ‖q‖ := ContinuousMap.norm_coe_le_norm q t
      have hpos : 0 < 32 * Real.pi * a * M₂ + 1 := by positivity
      have hlt : ‖h‖ < ε / (32 * Real.pi * a * M₂ + 1) := lt_of_lt_of_le hh (min_le_right _ _)
      have hlt2 := (lt_div_iff₀ hpos).mp hlt
      have hle2 : 32 * Real.pi * a * M₂ * ‖h‖ ≤ (32 * Real.pi * a * M₂ + 1) * ‖h‖ := by
        have : (32 * Real.pi * a * M₂ + 1) * ‖h‖ = 32 * Real.pi * a * M₂ * ‖h‖ + ‖h‖ := by ring
        linarith [norm_nonneg h]
      linarith
    exact hderiv.differentiableAt.differentiableWithinAt
  -- Step 5: Restrict holomorphic `solC · t` to `ℝ` via `DifferentiableOn.analyticOnNhd`:
  have hopenS : IsOpen {w : ℂ | |w.im| < δ / 2} :=
    isOpen_lt Complex.continuous_im.abs continuous_const
  have hreal_an : ∀ t : KleinDom, AnalyticOnNhd ℝ (fun x : ℝ => kleinSol c n₀ a x t.1) Set.univ := by
    intro t x _
    have hanC : AnalyticAt ℂ (fun w : ℂ => solC w t) (x : ℂ) :=
      (hsolC_holo t).analyticOnNhd hopenS (x : ℂ) (by simp; linarith)
    have hanR : AnalyticAt ℝ (fun y : ℝ => Complex.reCLM (solC (y : ℂ) t)) x :=
      (Complex.reCLM.analyticAt _).comp ((hanC.restrictScalars).comp (Complex.ofRealCLM.analyticAt x))
    refine hanR.congr (Filter.Eventually.of_forall fun y => ?_)
    simp [hsolC_real y t]
  have hQ_an : AnalyticOnNhd ℝ (kleinQ c n₀ a) Set.univ :=
    hreal_an ⟨Real.pi, ⟨le_of_lt Real.pi_pos, by linarith [Real.pi_pos]⟩⟩
  have hR_an : AnalyticOnNhd ℝ (kleinR c n₀ a) Set.univ := fun x hx => (hQ_an x hx).neg
  have hP_an : AnalyticOnNhd ℝ (kleinP c n₀ a) Set.univ :=
    hreal_an ⟨2 * Real.pi, ⟨by positivity, le_rfl⟩⟩
  exact ⟨hQ_an, hR_an, hP_an⟩

end SurfaceCycles
