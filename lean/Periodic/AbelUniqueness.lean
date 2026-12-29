-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Periodic

/-- A polynomial in the two circle coordinates is continuous in the angle. -/
theorem Trig.continuous {d : ℕ} {g : ℝ → ℝ} (hg : Trig d g) : Continuous g := by
  obtain ⟨f, hf, heq⟩ := hg
  rw [show g = fun t => f (cos t) (sin t) from funext heq]
  clear heq
  induction hf with
  | const => exact continuous_const
  | fst => exact continuous_cos
  | snd => exact continuous_sin
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh
  | mono _ _ ih => exact ih

/-- The coefficients in increasing order of state degree are zero, zero, B and A. -/
theorem abel_trig {d : ℕ} {A B : ℝ → ℝ} (ha : Trig d A) (hb : Trig d B) :
    TrigEquation 3 d (abel A B) := by
  have hz : Trig d (fun _ => 0) :=
    ⟨_, (Deg.const 0).mono (Nat.zero_le d), fun _ => rfl⟩
  refine ⟨![fun _ => 0, fun _ => 0, B, A], ?_, ?_⟩
  · intro j
    fin_cases j
    · exact hz
    · exact hz
    · exact hb
    · exact ha
  · funext t x
    simp [scalarEq, Fin.sum_univ_four, abel, add_comm]

/-- Along two solutions the difference satisfies a homogeneous linear equation.
Its coefficient is bounded on the closed interval even where the graphs meet. -/
theorem abel_solves_eqOn {A B u v : ℝ → ℝ} {a b : ℝ}
    (ha : Continuous A) (hb : Continuous B)
    (hu : Solves (abel A B) a b u) (hv : Solves (abel A B) a b v)
    (hinit : u a = v a) : EqOn u v (Icc a b) := by
  have cu : ContinuousOn u (Icc a b) :=
    fun t ht => (hu t ht).continuousAt.continuousWithinAt
  have cv : ContinuousOn v (Icc a b) :=
    fun t ht => (hv t ht).continuousAt.continuousWithinAt
  let c := fun t => A t * (u t ^ 2 + u t * v t + v t ^ 2) + B t * (u t + v t)
  have hc : ContinuousOn c (Icc a b) :=
    (ha.continuousOn.mul (((cu.pow 2).add (cu.mul cv)).add (cv.pow 2))).add
      (hb.continuousOn.mul (cu.add cv))
  obtain ⟨K, hK⟩ := isCompact_Icc.bddAbove_image hc.norm
  have hd : ∀ t ∈ Ico a b, HasDerivWithinAt (u - v) (c t * (u - v) t) (Ici t) t := by
    intro t ht
    have ht' := Ico_subset_Icc_self ht
    rw [show c t * (u - v) t = abel A B t (u t) - abel A B t (v t) by
      simp only [c, Pi.sub_apply, abel]
      ring]
    exact ((hu t ht').sub (hv t ht')).hasDerivWithinAt
  have bound : ∀ t ∈ Ico a b, ‖c t * (u - v) t‖ ≤ K * ‖(u - v) t‖ := by
    intro t ht
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hK ⟨t, Ico_subset_Icc_self ht, rfl⟩) (norm_nonneg _)
  intro t ht
  exact sub_eq_zero.mp (eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (cu.sub cv) hd (sub_eq_zero.mpr hinit) bound t ht)

/-- The initial value determines a unique endpoint whenever a solution exists. -/
theorem abel_ends_unique {A B : ℝ → ℝ} {T x y z : ℝ}
    (ha : Continuous A) (hb : Continuous B) (hT : 0 ≤ T)
    (hy : Ends (abel A B) T x y) (hz : Ends (abel A B) T x z) : y = z := by
  obtain ⟨u, hu, hu₀, rfl⟩ := hy
  obtain ⟨v, hv, hv₀, rfl⟩ := hz
  exact abel_solves_eqOn ha hb hu hv (hu₀.trans hv₀.symm) (right_mem_Icc.mpr hT)

/-- Endpoint uniqueness makes every nearby fixed point a zero of the same
displacement. At a simple fixed point its slopes tend to a nonzero limit. -/
theorem Simple.isolated_of_ends_unique {f : Scalar} {T x : ℝ} (hs : Simple f T x)
    (unique : ∀ {a b c}, Ends f T a b → Ends f T a c → b = c) :
    Isolated (Fixed f T) x := by
  obtain ⟨hx, R, hRx, hR, m, hm, hne⟩ := hs
  refine ⟨hx, ?_⟩
  have hd : HasDerivAt (fun y => R y - y) (m - 1) x := hm.sub (hasDerivAt_id' x)
  filter_upwards [hR.filter_mono nhdsWithin_le_nhds,
    hd.tendsto_slope.eventually_ne (sub_ne_zero.mpr hne)] with y hy hslope
  intro hfix
  have heq : R y = y := unique hy hfix
  exact hslope (by simp [slope_def_field, heq, hRx])

/-- Count the original initial values, preserving their distinctness. -/
theorem abel_isolated {d N : ℕ} {A B : ℝ → ℝ} (ha : Trig d A) (hb : Trig d B)
    (h : ManyPositive (abel A B) turn N) : Many (Isolated (Fixed (abel A B) turn)) N := by
  obtain ⟨u, hinj, hu⟩ := h
  refine ⟨fun i => u i 0, hinj, fun i => ?_⟩
  apply (hu i).2.2.2.isolated_of_ends_unique
  exact fun h₁ h₂ => abel_ends_unique ha.continuous hb.continuous
    (by unfold turn; positivity) h₁ h₂

/-! ### A positive hyperbolic equilibrium

For the autonomous field x³ − x², the coordinate w = (1 − 1/x) exp(−(1 − 1/x))
satisfies w' = w along solutions. We construct the local flow by inverting this
coordinate near x = 1. -/

private def abelOneCoord (x : ℝ) : ℝ := (1 - x⁻¹) * exp (-(1 - x⁻¹))

private theorem abelOneCoord_deriv {x : ℝ} (hx : x ≠ 0) :
    HasStrictDerivAt abelOneCoord (exp (-(1 - x⁻¹)) / x ^ 3) x := by
  have h := (hasStrictDerivAt_inv hx).const_sub 1
  convert h.fun_mul h.neg.exp using 1
  · rfl
  simp only [Pi.neg_apply]
  field_simp
  ring

/-- The linearizing coordinate has derivative one at the equilibrium. -/
private theorem abel_one_chart :
    ∃ e : OpenPartialHomeomorph ℝ ℝ, 1 ∈ e.source ∧ e 1 = 0 ∧ HasDerivAt e 1 1 ∧
      ∀ x : ℝ, x ≠ 0 → ∃ m : ℝ, m ≠ 0 ∧ HasDerivAt e m x ∧
        m * (x ^ 3 - x ^ 2) = e x := by
  have h : HasStrictDerivAt abelOneCoord 1 1 := by
    simpa using abelOneCoord_deriv (one_ne_zero : (1 : ℝ) ≠ 0)
  have hf := h.hasStrictFDerivAt_equiv one_ne_zero
  refine ⟨hf.toOpenPartialHomeomorph abelOneCoord, hf.mem_toOpenPartialHomeomorph_source,
    show abelOneCoord 1 = 0 by simp [abelOneCoord], h.hasDerivAt, ?_⟩
  intro x hx
  refine ⟨_, div_ne_zero (exp_pos _).ne' (pow_ne_zero 3 hx),
    (abelOneCoord_deriv hx).hasDerivAt, ?_⟩
  change _ = abelOneCoord x
  unfold abelOneCoord
  field_simp

/-- The local time-T map at one has multiplier exp T. -/
theorem abel_one_return (T : ℝ) :
    ∃ R : ℝ → ℝ, R 1 = 1 ∧
      (∀ᶠ y in 𝓝 1, Ends (abel (fun _ => 1) (fun _ => -1)) T y (R y)) ∧
      HasDerivAt R (exp T) 1 := by
  obtain ⟨e, h1, he, hd, hlin⟩ := abel_one_chart
  have h0 : 0 ∈ e.target := he ▸ e.map_source h1
  have hi : e.symm 0 = 1 := by rw [← he, e.left_inv h1]
  have hdi : HasDerivAt e.symm 1 0 := by
    simpa only [inv_one] using e.hasDerivAt_symm h0 one_ne_zero (by rw [hi]; exact hd)
  refine ⟨fun y => e.symm (exp T * e y), by simp [he, hi], ?_, ?_⟩
  · -- Compactness gives a single neighborhood of initial values for the whole interval.
    have good : ∀ᶠ z in 𝓝 (0 : ℝ), z ∈ e.target ∧ e.symm z ≠ 0 :=
      (e.open_target.eventually_mem h0).and (hdi.continuousAt.eventually_ne (by simp [hi]))
    have uniform : ∀ᶠ y in 𝓝 (1 : ℝ), ∀ t ∈ Icc 0 T,
        exp t * e y ∈ e.target ∧ e.symm (exp t * e y) ≠ 0 := by
      apply isCompact_Icc.eventually_forall_of_forall_eventually
      intro t _
      have hc : ContinuousAt (fun p : ℝ × ℝ => exp p.2 * e p.1) (1, t) :=
        continuous_snd.continuousAt.rexp.mul
          (hd.continuousAt.comp_of_eq continuous_fst.continuousAt rfl)
      exact hc.tendsto.eventually (by simpa only [he, mul_zero] using good)
    filter_upwards [e.eventually_left_inverse h1, uniform] with y hy hyt
    refine ⟨fun t => e.symm (exp t * e y), ?_, by simp [hy], rfl⟩
    intro t ht
    obtain ⟨hz, hn⟩ := hyt t ht
    obtain ⟨m, hm, hder, hmul⟩ := hlin _ hn
    have hinv := e.hasDerivAt_symm hz hm hder
    have hflow := hinv.comp t ((hasDerivAt_exp t).mul_const (e y))
    rw [e.right_inv hz] at hmul
    rw [← hmul, inv_mul_cancel_left₀ hm] at hflow
    simpa only [abel, one_mul, neg_one_mul, sub_eq_add_neg, Function.comp_def] using hflow
  · have hR := hdi.comp_of_eq 1 (hd.const_mul (exp T)) (by simp [he])
    simpa only [one_mul, mul_one, Function.comp_def] using hR

/-- The constant graph at one is positive and hyperbolic for A = 1 and B = −1. -/
theorem abel_one_positiveGraph :
    PositiveGraph (abel (fun _ => 1) (fun _ => -1)) turn (fun _ => 1) := by
  have hs : Solves (abel (fun _ => 1) (fun _ => -1)) 0 turn (fun _ => 1) := by
    intro t _
    simpa [abel] using hasDerivAt_const t (1 : ℝ)
  obtain ⟨R, hR, hends, hder⟩ := abel_one_return turn
  refine ⟨hs, rfl, fun _ _ => zero_lt_one, ⟨_, hs, rfl, rfl⟩, R, hR, hends,
    exp turn, hder, ?_⟩
  exact (one_lt_exp_iff.mpr (by unfold turn; positivity)).ne'

/-- The equilibrium gives a one-element family of positive hyperbolic graphs. -/
theorem abel_one_manyPositive :
    ManyPositive (abel (fun _ => 1) (fun _ => -1)) turn 1 :=
  ⟨fun _ _ => 1, fun _ _ _ => Subsingleton.elim _ _, fun _ => abel_one_positiveGraph⟩

/-- In particular the initial value one is itself isolated among all fixed points. -/
theorem abel_one_isolated :
    Isolated (Fixed (abel (fun _ => 1) (fun _ => -1)) turn) 1 := by
  apply abel_one_positiveGraph.2.2.2.isolated_of_ends_unique
  exact fun h₁ h₂ => abel_ends_unique continuous_const continuous_const
    (by unfold turn; positivity) h₁ h₂

end Periodic
