-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs

@[expose] public section
noncomputable section

open Real Set Filter Topology
open scoped ContDiff

namespace Periodic.Reversal

variable {W : Field} {γ η : ℝ → Plane}

/-! ### Uniqueness and reflection -/

/-- Local uniqueness propagates along any open interval of common existence. -/
private theorem uniqueOn {U : Set ℝ} (hW : ContDiff ℝ 1 W)
    (ho : IsOpen U) (hc : IsPreconnected U)
    (hγ : ∀ t ∈ U, HasDerivAt γ (W (γ t)) t)
    (hη : ∀ t ∈ U, HasDerivAt η (W (η t)) t)
    {a : ℝ} (ha : a ∈ U) (he : γ a = η a) : EqOn γ η U := by
  intro b hb
  suffices γ a = η a ↔ γ b = η b from this.mp he
  apply hc.induction₂ (fun x y => γ x = η x ↔ γ y = η y) _ _ _ ha hb
  · intro x hx
    apply Eventually.filter_mono nhdsWithin_le_nhds
    by_cases h : γ x = η x
    · obtain ⟨K, S, hS, hK⟩ := hW.locallyLipschitz (γ x)
      have heq : γ =ᶠ[𝓝 x] η := by
        refine ODE_solution_unique_of_eventually (v := fun _ => W) (s := fun _ => S)
          (Eventually.of_forall fun _ => hK) ?_ ?_ h
        · filter_upwards [ho.mem_nhds hx, (hγ x hx).continuousAt hS] with y hy hyS
          exact ⟨hγ y hy, hyS⟩
        · rw [h] at hS
          filter_upwards [ho.mem_nhds hx, (hη x hx).continuousAt hS] with y hy hyS
          exact ⟨hη y hy, hyS⟩
      filter_upwards [heq] with y hy
      exact iff_of_true h hy
    · filter_upwards [((hγ x hx).continuousAt.ne_iff_eventually_ne
        (hη x hx).continuousAt).mp h] with y hy
      exact iff_of_false h hy
  · exact fun _ _ _ _ _ _ h k => h.trans k
  · exact fun _ _ _ _ h => h.symm

theorem path_unique (hW : ContDiff ℝ 1 W) (hγ : IsPath W γ) (hη : IsPath W η)
    {a : ℝ} (he : γ a = η a) : γ = η := by
  funext t
  exact uniqueOn hW isOpen_univ isPreconnected_univ (fun x _ => hγ x)
    (fun x _ => hη x) (mem_univ a) he (mem_univ t)

theorem path_ne_zero (hW : ContDiff ℝ 1 W) (h0 : W 0 = 0) (hγ : IsPath W γ)
    (hp : γ 0 ≠ 0) (t : ℝ) : γ t ≠ 0 := by
  intro he
  have hz : IsPath W (fun _ => 0) := fun u => by
    rw [h0]
    exact hasDerivAt_const u (0 : Plane)
  exact hp (congrFun (path_unique hW hγ hz he) 0)

/-- Reflection across the fixed axis of the time reversal. -/
def reflect (z : Plane) : Plane := (z.1, -z.2)

@[simp] theorem reflect_reflect (z : Plane) : reflect (reflect z) = z := by
  simp [reflect]

private theorem components {t : ℝ} {v : Plane} (h : HasDerivAt γ v t) :
    HasDerivAt (fun s => (γ s).1) v.1 t ∧ HasDerivAt (fun s => (γ s).2) v.2 t :=
  ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h,
   (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h⟩

theorem reflected_path (hr : reversible W) (hγ : IsPath W γ) (a : ℝ) :
    IsPath W (fun t => reflect (γ (2 * a - t))) := by
  intro t
  obtain ⟨hx, hy⟩ := components ((hγ (2 * a - t)).comp_const_sub (2 * a) t)
  unfold reflect
  rw [hr]
  simpa using hx.prodMk hy.neg

/-- An axis hit identifies the whole reflected solution with the original one. -/
theorem reflection_at_hit (hW : ContDiff ℝ 1 W) (hr : reversible W) (hγ : IsPath W γ)
    {a : ℝ} (ha : (γ a).2 = 0) (t : ℝ) : γ (2 * a - t) = reflect (γ t) := by
  have he : (fun u => reflect (γ (2 * a - u))) a = γ a := by
    simp [show 2 * a - a = a by ring, reflect, ha, Prod.ext_iff]
  have h := congrFun (path_unique hW (reflected_path hr hγ a) hγ he) t
  simpa using congrArg reflect h

theorem periodic_of_hits (hW : ContDiff ℝ 1 W) (hr : reversible W) (hγ : IsPath W γ)
    {a b : ℝ} (ha : (γ a).2 = 0) (hb : (γ b).2 = 0) :
    Function.Periodic γ (2 * (b - a)) := by
  intro t
  rw [show t + 2 * (b - a) = 2 * b - (2 * a - t) by ring,
    reflection_at_hit hW hr hγ hb, reflection_at_hit hW hr hγ ha, reflect_reflect]

/-! ### Primitives with uniformly positive derivative -/

private theorem integral_deriv {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun u => ∫ x in (0 : ℝ)..u, f x) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt

private theorem constant_of_zero_deriv {f : ℝ → ℝ} (h : ∀ t, HasDerivAt f 0 t)
    (a b : ℝ) : f a = f b :=
  is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) a b

private theorem surjective_of_lower_bound {f g : ℝ → ℝ} {c : ℝ}
    (hf : ∀ t, HasDerivAt f (g t) t) (hc : 0 < c) (hg : ∀ t, c ≤ g t) :
    Function.Surjective f := by
  have hd : Differentiable ℝ f := fun t => (hf t).differentiableAt
  have hm := mul_sub_le_image_sub_of_le_deriv hd (C := c)
    (fun t => (hf t).deriv.symm ▸ hg t)
  intro y
  let r := |y - f 0| / c
  have hr : 0 ≤ r := by unfold r; positivity
  have he : c * r = |y - f 0| := mul_div_cancel₀ _ hc.ne'
  have hl := hm (neg_nonpos.mpr hr)
  have hu := hm hr
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (neg_le_self hr) hd.continuous.continuousOn
    (show y ∈ Icc (f (-r)) (f r) from
      ⟨by linarith [neg_le_abs (y - f 0)], by linarith [le_abs_self (y - f 0)]⟩)
  exact ⟨x, hx⟩

/-! ### A clockwise angular coordinate along each punctured trajectory -/

/-- The angular velocity with positive sign for clockwise motion. -/
def angular (W : Field) (z : Plane) : ℝ :=
  (z.2 * (W z).1 - z.1 * (W z).2) / (z.1 ^ 2 + z.2 ^ 2)

/-- Euclidean radius, independent of the product norm used for the growth bound. -/
def radius (z : Plane) : ℝ := √(z.1 ^ 2 + z.2 ^ 2)

private theorem radius_sq_pos {z : Plane} (hz : z ≠ 0) : 0 < z.1 ^ 2 + z.2 ^ 2 := by
  by_cases hx : z.1 = 0
  · have hy : z.2 ≠ 0 := fun hy => hz (Prod.ext hx hy)
    positivity
  · positivity

/-- Integrating the velocity avoids a branch cut after the initial choice of argument. -/
def angle (W : Field) (γ : ℝ → Plane) (t : ℝ) : ℝ :=
  -Complex.arg ⟨(γ 0).1, (γ 0).2⟩ + ∫ u in (0 : ℝ)..t, angular W (γ u)

theorem angle_deriv (hW : Continuous W) (hγ : IsPath W γ) (hne : ∀ t, γ t ≠ 0) (t : ℝ) :
    HasDerivAt (angle W γ) (angular W (γ t)) t := by
  have hc : Continuous γ := continuous_iff_continuousAt.mpr fun u => (hγ u).continuousAt
  have hw : Continuous (fun u => W (γ u)) := hW.comp hc
  have hf : Continuous (fun u => angular W (γ u)) := by
    exact ((hc.snd.mul hw.fst).sub (hc.fst.mul hw.snd)).div
      ((hc.fst.pow 2).add (hc.snd.pow 2)) (fun u => (radius_sq_pos (hne u)).ne')
  exact (integral_deriv hf t).const_add _

/-- The radial part of the velocity cancels in the derivatives of both unit coordinates. -/
private theorem unit_deriv (hγ : IsPath W γ) {t : ℝ} (ht : γ t ≠ 0) :
    HasDerivAt (fun u => (γ u).1 / radius (γ u))
      (angular W (γ t) * ((γ t).2 / radius (γ t))) t ∧
    HasDerivAt (fun u => (γ u).2 / radius (γ u))
      (-angular W (γ t) * ((γ t).1 / radius (γ t))) t := by
  obtain ⟨hx, hy⟩ := components (hγ t)
  have hp := radius_sq_pos ht
  have hr : radius (γ t) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  have hs : radius (γ t) ^ 2 = (γ t).1 ^ 2 + (γ t).2 ^ 2 := Real.sq_sqrt hp.le
  have hd : HasDerivAt (fun u => radius (γ u))
      ((2 * (γ t).1 * (W (γ t)).1 + 2 * (γ t).2 * (W (γ t)).2) /
        (2 * radius (γ t))) t := by
    simpa [radius] using ((hx.pow 2).add (hy.pow 2)).sqrt hp.ne'
  constructor
  · convert hx.div hd hr using 1
    unfold angular
    rw [← hs]
    field_simp
    rw [hs]
    ring
  · convert hy.div hd hr using 1
    unfold angular
    rw [← hs]
    field_simp
    rw [hs]
    ring

/-- The integrated angle describes the direction at every real time. -/
theorem direction (hW : Continuous W) (hγ : IsPath W γ) (hne : ∀ t, γ t ≠ 0) (t : ℝ) :
    (γ t).1 / radius (γ t) = cos (angle W γ t) ∧
    (γ t).2 / radius (γ t) = -sin (angle W γ t) := by
  let x (s : ℝ) := (γ s).1 / radius (γ s) - cos (angle W γ s)
  let y (s : ℝ) := (γ s).2 / radius (γ s) + sin (angle W γ s)
  -- The discrepancy satisfies the same skew-symmetric linear system.
  have hd (s : ℝ) : HasDerivAt (fun u => x u ^ 2 + y u ^ 2) 0 s := by
    obtain ⟨hx, hy⟩ := unit_deriv hγ (hne s)
    have ha := angle_deriv hW hγ hne s
    convert ((hx.sub ha.cos).pow 2).add ((hy.add ha.sin).pow 2) using 1
    simp only [Nat.cast_ofNat, Pi.sub_apply, Pi.add_apply]
    ring
  let z : ℂ := ⟨(γ 0).1, (γ 0).2⟩
  have hz : z ≠ 0 := by
    intro he
    exact hne 0 (Prod.ext (congrArg Complex.re he) (congrArg Complex.im he))
  have hn : ‖z‖ = radius (γ 0) := by
    simp [Complex.norm_def, Complex.normSq_apply, radius, z, pow_two]
  have ha0 : angle W γ 0 = -Complex.arg z := by simp [angle, z]
  have hx0 : x 0 = 0 := by
    simp [x, ha0, Complex.cos_arg hz, hn, show z.re = (γ 0).1 from rfl]
  have hy0 : y 0 = 0 := by
    simp [y, ha0, Complex.sin_arg, hn, show z.im = (γ 0).2 from rfl]
  have he := constant_of_zero_deriv hd t 0
  simp only [hx0, hy0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at he
  have hx : x t = 0 := by nlinarith [sq_nonneg (y t)]
  have hy : y t = 0 := by nlinarith [sq_nonneg (x t)]
  exact ⟨sub_eq_zero.mp hx, eq_neg_of_add_eq_zero_left hy⟩

/-- Each multiple of π corresponds to an axis hit. -/
private theorem axis_of_sin_zero (hW : Continuous W) (hγ : IsPath W γ)
    (hne : ∀ t, γ t ≠ 0) {u : ℝ} (hu : sin (angle W γ u) = 0) : (γ u).2 = 0 := by
  have hr : radius (γ u) ≠ 0 := (Real.sqrt_pos.2 (radius_sq_pos (hne u))).ne'
  have h := (direction hW hγ hne u).2
  rw [hu, neg_zero, div_eq_iff hr, zero_mul] at h
  exact h

/-- From an axis hit the next crossing occurs precisely half a turn later. -/
theorem next_axis_hit (hW : Continuous W) (hγ : IsPath W γ) (hne : ∀ t, γ t ≠ 0)
    (hl : ∀ z ≠ 0, 1 / 2 ≤ angular W z) {a : ℝ} (ha : (γ a).2 = 0) :
    ∃ b : ℝ, a < b ∧ angle W γ b = angle W γ a + π ∧ (γ b).2 = 0 ∧
      γ b ≠ γ a ∧ ∀ t ∈ Ioo a b, (γ t).2 ≠ 0 := by
  have hd := angle_deriv hW hγ hne
  have hm := strictMono_of_hasDerivAt_pos hd (fun t => lt_of_lt_of_le (by norm_num) (hl _ (hne t)))
  have hs := surjective_of_lower_bound hd (by norm_num : (0:ℝ) < 1 / 2)
    (fun t => hl _ (hne t))
  obtain ⟨b, hb⟩ := hs (angle W γ a + π)
  have hsin (u : ℝ) (hu : (γ u).2 = 0) : sin (angle W γ u) = 0 := by
    have hy := (direction hW hγ hne u).2
    rw [hu, zero_div] at hy
    linarith
  have hsa := hsin a ha
  refine ⟨b, hm.lt_iff_lt.mp (by linarith [pi_pos]), hb,
    axis_of_sin_zero hW hγ hne (by rw [hb, sin_add_pi, hsa, neg_zero]), ?_, ?_⟩
  · intro he
    have hc := (direction hW hγ hne b).1
    rw [he, (direction hW hγ hne a).1, hb, cos_add_pi] at hc
    have hz : cos (angle W γ a) = 0 := by linarith
    have h := sin_sq_add_cos_sq (angle W γ a)
    norm_num [hsa, hz] at h
  · intro t ht he
    have hp := sin_pos_of_pos_of_lt_pi (sub_pos.mpr (hm ht.1)) (by linarith [hm ht.2])
    simp [sin_sub, hsin t he, hsa] at hp

/-- The lower speed bound guarantees two successive crossings of the fixed axis. -/
theorem axis_hits (hW : Continuous W) (hγ : IsPath W γ) (hne : ∀ t, γ t ≠ 0)
    (hl : ∀ z ≠ 0, 1 / 2 ≤ angular W z) :
    ∃ a b : ℝ, a < b ∧ angle W γ a = 0 ∧ angle W γ b = π ∧
      (γ a).2 = 0 ∧ (γ b).2 = 0 ∧ ∀ t ∈ Ioo a b, (γ t).2 ≠ 0 := by
  obtain ⟨a, ha⟩ := surjective_of_lower_bound (angle_deriv hW hγ hne)
    (by norm_num : (0:ℝ) < 1 / 2) (fun t => hl _ (hne t)) 0
  have ha' := axis_of_sin_zero hW hγ hne (u := a) (by rw [ha, sin_zero])
  obtain ⟨b, hab, hb, hb', _, h⟩ := next_axis_hit hW hγ hne hl ha'
  exact ⟨a, b, hab, ha, by rw [hb, ha, zero_add], ha', hb', h⟩

private theorem angular_reflect (hr : reversible W) (z : Plane) :
    angular W (reflect z) = angular W z := by
  unfold angular reflect
  rw [hr]
  simp

/-- The lift of the angle reflects about its value at a crossing. -/
theorem angle_reflection (hW : ContDiff ℝ 1 W) (hr : reversible W) (hγ : IsPath W γ)
    (hne : ∀ t, γ t ≠ 0) {a : ℝ} (ha : (γ a).2 = 0) (t : ℝ) :
    angle W γ (2 * a - t) = 2 * angle W γ a - angle W γ t := by
  have hd := angle_deriv hW.continuous hγ hne
  have hsum (u : ℝ) : HasDerivAt (fun s => angle W γ (2 * a - s) + angle W γ s) 0 u := by
    convert ((hd (2 * a - u)).comp_const_sub (2 * a) u).add (hd u) using 1
    rw [reflection_at_hit hW hr hγ ha, angular_reflect hr, neg_add_cancel]
  have he := constant_of_zero_deriv hsum t a
  rw [show 2 * a - a = a by ring] at he
  linarith

/-- A return before one turn would give a strictly intermediate angle with cosine one. -/
theorem leastPeriod_of_turn (hW : Continuous W) (hγ : IsPath W γ)
    (hne : ∀ t, γ t ≠ 0) (hm : StrictMono (angle W γ)) {T : ℝ}
    (hp : Function.Periodic γ T) (ht : angle W γ T = angle W γ 0 + 2 * π) :
    LeastPeriod γ T := by
  refine ⟨hm.lt_iff_lt.mp (by linarith [pi_pos]), hp, ?_⟩
  intro s hs he
  have h₁ := direction hW hγ hne s
  rw [he] at h₁
  have h₀ := direction hW hγ hne 0
  have hc := h₁.1.symm.trans h₀.1
  have hsin := neg_injective (h₁.2.symm.trans h₀.2)
  have hd : cos (angle W γ s - angle W γ 0) = 1 := by
    rw [cos_sub, hc, hsin, ← sq, ← sq, add_comm, sin_sq_add_cos_sq]
  have hpos := hm hs.1
  have hlt := hm hs.2
  have hz := (cos_eq_one_iff_of_lt_of_lt (by linarith [pi_pos]) (by linarith)).mp hd
  linarith

/-- The two reflections advance the lifted angle by one full turn. The upper and lower
angular speed bounds give uniform bounds for the least period in normalized time. -/
theorem normalized_period (hW : ContDiff ℝ 1 W) (hr : reversible W) (hγ : IsPath W γ)
    (hne : ∀ t, γ t ≠ 0)
    (ha : ∀ z ≠ 0, 1 / 2 ≤ angular W z ∧ angular W z ≤ 3 / 2) :
    ∃ T : ℝ, LeastPeriod γ T ∧ T ∈ Icc (4 * π / 3) (4 * π) ∧
      ∀ t, angle W γ (t + T) = angle W γ t + 2 * π := by
  obtain ⟨a, b, _, ha₀, hbπ, ha', hb', _⟩ :=
    axis_hits hW.continuous hγ hne (fun z hz => (ha z hz).1)
  let T := 2 * (b - a)
  have hp : Function.Periodic γ T := periodic_of_hits hW hr hγ ha' hb'
  have ht (t : ℝ) : angle W γ (t + T) = angle W γ t + 2 * π := by
    rw [show t + T = 2 * b - (2 * a - t) by unfold T; ring,
      angle_reflection hW hr hγ hne hb', angle_reflection hW hr hγ hne ha', ha₀, hbπ]
    ring
  have hd := angle_deriv hW.continuous hγ hne
  have hm := strictMono_of_hasDerivAt_pos hd
    (fun t => lt_of_lt_of_le (by norm_num) (ha _ (hne t)).1)
  have hturn := ht 0
  rw [zero_add] at hturn
  have hleast := leastPeriod_of_turn hW.continuous hγ hne hm hp hturn
  refine ⟨T, hleast, ?_, ht⟩
  have hd' : Differentiable ℝ (angle W γ) := fun x => (hd x).differentiableAt
  have hlo := mul_sub_le_image_sub_of_le_deriv hd' (C := 1 / 2)
    (fun t => by rw [(hd t).deriv]; exact (ha _ (hne t)).1) hleast.1.le
  have hhi := image_sub_le_mul_sub_of_deriv_le hd' (C := 3 / 2)
    (fun t => by rw [(hd t).deriv]; exact (ha _ (hne t)).2) hleast.1.le
  constructor <;> linarith

/-! ### Positive changes of speed -/

/-- The new time elapsed by the old time `t`. -/
def elapsed (speed : Plane → ℝ) (γ : ℝ → Plane) (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, (speed (γ u))⁻¹

/-- The inverse change of time is global because the positive reciprocal speed has
a positive minimum on the compact image of one period. -/
theorem time_change {speed : Plane → ℝ} (hs : Continuous speed) (hp : ∀ z, 0 < speed z)
    (hγ : IsPath W γ) {T : ℝ} (hT : LeastPeriod γ T) :
    OrbitAt (fun z => speed z • W z) (γ 0) (elapsed speed γ T) (range γ) := by
  have hc : Continuous γ := continuous_iff_continuousAt.mpr fun u => (hγ u).continuousAt
  have hk : IsCompact (range γ) := by
    rw [← hT.2.1.image_Icc hT.1 0]
    exact isCompact_Icc.image hc
  have hi : Continuous (fun z => (speed z)⁻¹) := hs.inv₀ fun z => (hp z).ne'
  obtain ⟨p, _, hmin⟩ := hk.exists_isMinOn (range_nonempty γ) hi.continuousOn
  have hd (t : ℝ) : HasDerivAt (elapsed speed γ) (speed (γ t))⁻¹ t :=
    integral_deriv (hi.comp hc) t
  have hm := strictMono_of_hasDerivAt_pos hd fun t => inv_pos.mpr (hp _)
  have hon := surjective_of_lower_bound hd (inv_pos.mpr (hp p))
    (fun t => hmin (mem_range_self t))
  let e : ℝ ≃o ℝ := hm.orderIsoOfSurjective (elapsed speed γ) hon
  have he0 : e 0 = 0 := by change elapsed speed γ 0 = 0; simp [elapsed]
  have hi0 : e.symm 0 = 0 := e.symm_apply_eq.mpr he0.symm
  have hshift (t : ℝ) : e (t + T) = e t + e T := by
    have hconst (u : ℝ) : HasDerivAt (fun s => e (s + T) - e s) 0 u := by
      have h := ((hd (u + T)).comp_add_const u T).sub (hd u)
      rw [hT.2.1 u, sub_self] at h
      exact h
    have h := constant_of_zero_deriv hconst t 0
    rw [zero_add, he0] at h
    linarith
  change OrbitAt _ _ (e T) _
  refine ⟨γ ∘ e.symm, ?_, by simp [hi0], ⟨?_, ?_, ?_⟩, ?_⟩
  · intro t
    have hinv : HasDerivAt e.symm (speed (γ (e.symm t))) t := by
      have hf : HasDerivAt e (speed (γ (e.symm t)))⁻¹ (e.symm t) := hd _
      simpa using hf.of_local_left_inverse (g := e.symm) e.symm.continuous.continuousAt
        (inv_ne_zero (hp _).ne') (Eventually.of_forall e.apply_symm_apply)
    exact (hγ _).scomp t hinv
  · exact he0 ▸ e.strictMono hT.1
  · intro t
    have h : e.symm (t + e T) = e.symm t + T := by
      rw [e.symm_apply_eq, hshift, e.apply_symm_apply]
    simp only [Function.comp_apply, h, hT.2.1 (e.symm t)]
  · intro s hs'
    have h1 := e.symm.strictMono hs'.1
    have h2 := e.symm.strictMono hs'.2
    rw [hi0] at h1
    rw [e.symm_apply_apply] at h2
    simpa only [Function.comp_apply, hi0] using hT.2.2 (e.symm s) ⟨h1, h2⟩
  · exact e.symm.surjective.range_comp γ

theorem center_time_change {speed : Plane → ℝ} (hs : Continuous speed) (hp : ∀ z, 0 < speed z)
    (h : CenterAtZero W) : CenterAtZero (fun z => speed z • W z) := by
  refine ⟨by simp [h.1], ?_⟩
  intro p he
  obtain ⟨T, _, γ, hγ, rfl, hT, rfl⟩ := h.2 p he
  exact ⟨elapsed speed γ T, range γ, time_change hs hp hγ hT⟩

/-! ### Continuation for fields of at most linear growth

Local existence holds uniformly for initial points in a compact ball. Grönwall's
inequality keeps every finite segment in such a ball, so the set of attainable
times is both open and closed. -/

private structure Arc (W : Field) where
  domain : Set ℝ
  curve : ℝ → Plane
  open_domain : IsOpen domain
  interval : IsPreconnected domain
  solves : ∀ t ∈ domain, HasDerivAt curve (W (curve t)) t

private theorem Arc.agree (hW : ContDiff ℝ 1 W) (a b : Arc W) {x : ℝ}
    (ha : x ∈ a.domain) (hb : x ∈ b.domain) (he : a.curve x = b.curve x) :
    EqOn a.curve b.curve (a.domain ∩ b.domain) :=
  uniqueOn hW (a.open_domain.inter b.open_domain)
    (a.interval.ordConnected.inter b.interval.ordConnected).isPreconnected
    (fun t ht => a.solves t ht.1) (fun t ht => b.solves t ht.2) ⟨ha, hb⟩ he

private theorem Arc.glue (hW : ContDiff ℝ 1 W) (a b : Arc W) {x : ℝ}
    (ha : x ∈ a.domain) (hb : x ∈ b.domain) (he : a.curve x = b.curve x) :
    ∃ c : Arc W, c.domain = a.domain ∪ b.domain ∧ EqOn c.curve a.curve a.domain := by
  classical
  let f := a.domain.piecewise a.curve b.curve
  have hf : EqOn f a.curve a.domain := a.domain.piecewise_eqOn _ _
  have hg : EqOn f b.curve b.domain := by
    intro t ht
    by_cases ht' : t ∈ a.domain
    · exact (hf ht').trans (a.agree hW b ha hb he ⟨ht', ht⟩)
    · exact a.domain.piecewise_eqOn_compl _ _ ht'
  refine ⟨⟨_, f, a.open_domain.union b.open_domain,
    IsPreconnected.union x ha hb a.interval b.interval, ?_⟩, rfl, hf⟩
  intro t ht
  rcases ht with ht | ht
  · rw [hf ht]
    exact (a.solves t ht).congr_of_eventuallyEq (hf.eventuallyEq_of_mem (a.open_domain.mem_nhds ht))
  · rw [hg ht]
    exact (b.solves t ht).congr_of_eventuallyEq (hg.eventuallyEq_of_mem (b.open_domain.mem_nhds ht))

private theorem growth_forward {K t : ℝ} (ht : 0 ≤ t)
    (hg : ∀ z, ‖W z‖ ≤ K * ‖z‖)
    (hγ : ∀ u ∈ Icc 0 t, HasDerivAt γ (W (γ u)) u) :
    ‖γ t‖ ≤ ‖γ 0‖ * exp (K * t) := by
  have hb := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := γ) (f' := fun x => W (γ x)) (K := K) (ε := 0) (a := 0) (b := t)
    (fun x hx => (hγ x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hγ x (Ico_subset_Icc_self hx)).hasDerivWithinAt) le_rfl
    (fun x _ => by rw [add_zero]; exact hg _) t (right_mem_Icc.mpr ht)
  simpa only [sub_zero, gronwallBound_ε0] using hb

private theorem Arc.growth {K : ℝ} (hg : ∀ z, ‖W z‖ ≤ K * ‖z‖) (a : Arc W)
    (h0 : 0 ∈ a.domain) {t : ℝ} (ht : t ∈ a.domain) :
    ‖a.curve t‖ ≤ ‖a.curve 0‖ * exp (K * |t|) := by
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h]
    exact growth_forward h hg (fun u hu => a.solves u (a.interval.Icc_subset h0 ht hu))
  · rw [abs_of_nonpos h]
    have hr (u : ℝ) (hu : u ∈ Icc 0 (-t)) :
        HasDerivAt (fun s => a.curve (0 - s)) (-W (a.curve (0 - u))) u := by
      have hu' : 0 - u ∈ Icc t 0 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      exact (a.solves _ (a.interval.Icc_subset ht h0 hu')).comp_const_sub 0 u
    simpa only [sub_zero, zero_sub, neg_neg] using
      growth_forward (W := fun z => -W z) (γ := fun s => a.curve (0 - s)) (K := K)
        (neg_nonneg.mpr h) (fun z => by simpa using hg z) hr

/-- A common short existence time for every initial value in a compact set. -/
private theorem local_arcs (hW : ContDiff ℝ 1 W) {B : Set Plane} (hB : IsCompact B) (t : ℝ) :
    ∀ᶠ x in 𝓝 t, ∀ z ∈ B, ∃ b : Arc W, x ∈ b.domain ∧ b.curve x = z ∧ t ∈ b.domain := by
  apply hB.eventually_forall_of_forall_eventually
  intro p _
  obtain ⟨r, hr, ε, hε, h⟩ :=
    (hW.contDiffAt (x := p)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt 0
  have hI : Ioo (t - ε) (t + ε) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  rw [nhds_prod_eq]
  filter_upwards [prod_mem_prod hI (Metric.closedBall_mem_nhds p hr)] with q hq
  obtain ⟨x, z⟩ := q
  obtain ⟨hx, hz⟩ := hq
  obtain ⟨f, hf, hd⟩ := h z hz
  change x ∈ Ioo (t - ε) (t + ε) at hx
  have hxt : t ∈ Ioo (x - ε) (x + ε) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hxx : x ∈ Ioo (x - ε) (x + ε) := ⟨by linarith, by linarith⟩
  refine ⟨⟨Ioo (x - ε) (x + ε), fun s => f (s - x), isOpen_Ioo, isPreconnected_Ioo, ?_⟩,
    hxx, by simpa using hf, hxt⟩
  intro s hs
  exact (hd (s - x) ⟨by linarith [hs.1], by linarith [hs.2]⟩).comp_sub_const s x

private def attainable (W : Field) (p : Plane) : Set ℝ :=
  {t | ∃ a : Arc W, 0 ∈ a.domain ∧ a.curve 0 = p ∧ t ∈ a.domain}

private theorem attainable_univ (hW : ContDiff ℝ 1 W) {K : ℝ} (hK : 0 ≤ K)
    (hg : ∀ z, ‖W z‖ ≤ K * ‖z‖) (p : Plane) : attainable W p = univ := by
  have hinit : 0 ∈ attainable W p :=
    (local_arcs hW (isCompact_singleton (x := p)) 0).self_of_nhds p rfl
  have ho : IsOpen (attainable W p) := by
    rw [isOpen_iff_mem_nhds]
    rintro t ⟨a, h0, ha, ht⟩
    filter_upwards [a.open_domain.mem_nhds ht] with s hs
    exact ⟨a, h0, ha, hs⟩
  have hc : IsClosed (attainable W p) := by
    rw [isClosed_iff_frequently]
    intro t ht
    let R := ‖p‖ * exp (K * (|t| + 1))
    have hl := local_arcs hW (isCompact_closedBall (0 : Plane) R) t
    have hb : ∀ᶠ x in 𝓝 t, |x| < |t| + 1 :=
      continuousAt_id.abs.eventually (gt_mem_nhds (by simp))
    obtain ⟨x, ⟨a, h0, ha, hx⟩, hx', hδ⟩ := (ht.and_eventually (hb.and hl)).exists
    have hmem : a.curve x ∈ Metric.closedBall (0 : Plane) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      calc
        ‖a.curve x‖ ≤ ‖a.curve 0‖ * exp (K * |x|) := a.growth hg h0 hx
        _ ≤ R := by
          rw [ha]
          exact mul_le_mul_of_nonneg_left
            (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx'.le hK)) (norm_nonneg _)
    obtain ⟨b, hbx, hb', hbt⟩ := hδ _ hmem
    obtain ⟨c, hc, he⟩ := a.glue hW b hx hbx hb'.symm
    exact ⟨c, hc.symm ▸ Or.inl h0, (he h0).trans ha, hc.symm ▸ Or.inr hbt⟩
  exact IsClopen.eq_univ ⟨hc, ho⟩ ⟨0, hinit⟩

/-- Global existence of an integral curve through any initial point for a continuously
differentiable planar field bounded in norm by a constant times the distance to zero. -/
theorem global_path (hW : ContDiff ℝ 1 W) {K : ℝ} (hK : 0 ≤ K)
    (hg : ∀ z, ‖W z‖ ≤ K * ‖z‖) (p : Plane) :
    ∃ γ, IsPath W γ ∧ γ 0 = p := by
  have h (t : ℝ) : ∃ a : Arc W, 0 ∈ a.domain ∧ a.curve 0 = p ∧ t ∈ a.domain := by
    change t ∈ attainable W p
    rw [attainable_univ hW hK hg]
    exact mem_univ t
  choose a ha using h
  refine ⟨fun t => (a t).curve t, ?_, (ha 0).2.1⟩
  intro t
  apply ((a t).solves t (ha t).2.2).congr_of_eventuallyEq
  filter_upwards [(a t).open_domain.mem_nhds (ha t).2.2] with u hu
  exact (a u).agree hW (a t) (ha u).1 (ha t).1
    ((ha u).2.1.trans (ha t).2.1.symm) ⟨(ha u).2.2, hu⟩

/-! ### The first return map on the axis -/

/-- The endpoint of a solution segment with no intervening hit of the axis. -/
def NextHit (W : Field) (p q : Plane) : Prop :=
  ∃ (γ : ℝ → Plane) (t : ℝ), IsPath W γ ∧ γ 0 = p ∧ 0 < t ∧ γ t = q ∧
    (γ t).2 = 0 ∧ ∀ s ∈ Ioo 0 t, (γ s).2 ≠ 0

/-- Advance to the next hit of the horizontal axis, fixing points without a next hit. -/
def axisStep (W : Field) (p : Plane) : Plane := by
  classical
  exact if h : ∃ q, NextHit W p q then h.choose else p

theorem axisStep_eq (hW : ContDiff ℝ 1 W) {p q : Plane} (h : NextHit W p q) :
    axisStep W p = q := by
  have hex : ∃ r, NextHit W p r := ⟨q, h⟩
  have hs : NextHit W p (axisStep W p) := by
    unfold axisStep
    rw [dite_eq_left hex]
    exact hex.choose_spec
  obtain ⟨γ, t, hγ, hγ₀, ht, rfl, hγt, hf⟩ := h
  obtain ⟨η, u, hη, hη₀, hu, he, hηu, hg⟩ := hs
  have heq := path_unique hW hγ hη (hγ₀.trans hη₀.symm)
  subst η
  rcases lt_trichotomy t u with hlt | rfl | hgt
  · exact (hg t ⟨ht, hlt⟩ hγt).elim
  · exact he.symm
  · exact (hf u ⟨hu, hgt⟩ hηu).elim

/-- On the punctured axis the first return map exchanges two distinct points.
Its discrete minimal period counts crossings, irrespective of the elapsed time. -/
theorem axisStep_minimalPeriod (hW : ContDiff ℝ 1 W) (hr : reversible W) (h0 : W 0 = 0)
    (hg : ∀ z, ‖W z‖ ≤ 3 / 2 * ‖z‖) (hl : ∀ z ≠ 0, 1 / 2 ≤ angular W z)
    {p : Plane} (hp : p ≠ 0) (hy : p.2 = 0) :
    Function.minimalPeriod (axisStep W) p = 2 := by
  obtain ⟨γ, hγ, rfl⟩ := global_path hW (by norm_num) hg p
  obtain ⟨t, ht, _, ht', hne, hf⟩ :=
    next_axis_hit hW.continuous hγ (path_ne_zero hW h0 hγ hp) hl hy
  have h₁ : axisStep W (γ 0) = γ t :=
    axisStep_eq hW ⟨γ, t, hγ, rfl, ht, rfl, ht', hf⟩
  have h₂ : axisStep W (γ t) = γ 0 := by
    apply axisStep_eq hW
    have hback : IsPath W (fun u => reflect (γ (t - u))) := by
      simpa only [mul_div_cancel₀ t (by norm_num : (2 : ℝ) ≠ 0)] using
        reflected_path hr hγ (t / 2)
    refine ⟨_, t, hback, ?_, ht, ?_, ?_, ?_⟩
    · simp [reflect, ht', Prod.ext_iff]
    · simp [reflect, hy, Prod.ext_iff]
    · simp [reflect, hy]
    · intro u hu
      exact neg_ne_zero.mpr (hf (t - u) ⟨sub_pos.mpr hu.2, sub_lt_self _ hu.1⟩)
  apply Function.minimalPeriod_eq_prime
  · change axisStep W (axisStep W (γ 0)) = γ 0
    rw [h₁, h₂]
  · exact fun he => hne (h₁.symm.trans he)

/-! ### The global center -/

/-- Every punctured trajectory of the normalized field has a least period of one turn. -/
theorem normalized_center (hW : ContDiff ℝ 1 W) (hr : reversible W) (h0 : W 0 = 0)
    (hg : ∀ z, ‖W z‖ ≤ 3 / 2 * ‖z‖)
    (ha : ∀ z ≠ 0, 1 / 2 ≤ angular W z ∧ angular W z ≤ 3 / 2) :
    CenterAtZero W := by
  refine ⟨h0, ?_⟩
  intro p hp
  obtain ⟨γ, hγ, he⟩ := global_path hW (by norm_num) hg p
  have hne := path_ne_zero hW h0 hγ (he.symm ▸ hp)
  obtain ⟨T, hT, _⟩ := normalized_period hW hr hγ hne ha
  exact ⟨T, range γ, γ, hγ, he, hT, rfl⟩

/-- A smooth reversible normalization with the given growth and angular velocity bounds
produces a global center after multiplication by any smooth positive speed. -/
theorem centerAtZero (hW : ContDiff ℝ ∞ W) (hr : reversible W) (h0 : W 0 = 0)
    (hg : ∀ z, ‖W z‖ ≤ 3 / 2 * ‖z‖)
    (ha : ∀ z ≠ 0, 1 / 2 ≤ (z.2 * (W z).1 - z.1 * (W z).2) / (z.1 ^ 2 + z.2 ^ 2) ∧
      (z.2 * (W z).1 - z.1 * (W z).2) / (z.1 ^ 2 + z.2 ^ 2) ≤ 3 / 2)
    (speed : Plane → ℝ) (hs : ContDiff ℝ ∞ speed) (hp : ∀ z, 0 < speed z) :
    CenterAtZero (fun z => speed z • W z) :=
  center_time_change hs.continuous hp (normalized_center (hW.of_le (by simp)) hr h0 hg ha)

end Periodic.Reversal
