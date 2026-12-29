-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Periodic.Clock

/-- The angle as a function of elapsed time is the increasing inverse of the
integral of reciprocal speed. One period of elapsed time advances it by one turn. -/
theorem existsAngle {w : ℝ → ℝ} (hw : Function.Periodic w turn) (hc : Continuous w)
    (hpos : ∀ θ, 0 < w θ) :
    ∃ a : ℝ ≃o ℝ, (∀ θ, a (∫ x in (0 : ℝ)..θ, (w x)⁻¹) = θ) ∧
      (∀ t, HasDerivAt a (w (a t)) t) ∧
      ∀ t, a (t + (∫ θ in (0 : ℝ)..turn, (w θ)⁻¹)) = a t + turn := by
  let v := fun θ => (w θ)⁻¹
  let τ := fun θ => ∫ x in (0 : ℝ)..θ, v x
  have hv : Continuous v := hc.inv₀ fun θ => (hpos θ).ne'
  have hvp : Function.Periodic v turn := hw.comp Inv.inv
  have hvpos : ∀ θ, 0 < v θ := fun θ => inv_pos.mpr (hpos θ)
  have hd : ∀ θ, HasDerivAt τ (v θ) θ :=
    fun θ => (hv.integral_hasStrictDerivAt 0 θ).hasDerivAt
  have hm : StrictMono τ := strictMono_of_hasDerivAt_pos hd hvpos
  have ht : 0 < turn := two_pi_pos
  have hT : 0 < τ turn := by
    simpa only [τ, intervalIntegral.integral_same] using hm ht
  -- The positive time gained on every turn makes the primitive unbounded at both ends.
  have hcont : Continuous τ := continuous_iff_continuousAt.mpr fun θ => (hd θ).continuousAt
  have hsurj : Function.Surjective τ := hcont.surjective
    (hvp.tendsto_atTop_intervalIntegral_of_pos hT ht)
    (hvp.tendsto_atBot_intervalIntegral_of_pos hT ht)
  let e := hm.orderIsoOfSurjective τ hsurj
  refine ⟨e.symm, e.symm_apply_apply, ?_, ?_⟩
  · intro t
    have hi : HasDerivAt e.symm (v (e.symm t))⁻¹ t :=
      HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt
        (hd (e.symm t)) (hvpos _).ne' (Eventually.of_forall e.apply_symm_apply)
    simpa only [v, inv_inv] using hi
  · have hshift (θ : ℝ) : e (θ + turn) = e θ + e turn := by
      change τ (θ + turn) = τ θ + τ turn
      simpa only [τ, zero_add] using
        hvp.intervalIntegral_add_eq_add 0 θ (fun x y => hv.intervalIntegrable x y)
    intro t
    change e.symm (t + e turn) = e.symm t + turn
    apply e.injective
    rw [e.apply_symm_apply, hshift, e.apply_symm_apply]

/-- A periodic angular parametrization with positive speed gives a solution
in physical time. The first angular return gives its least positive period. -/
theorem orbitOfAngle {V : Field} {γ : ℝ → Plane} {w : ℝ → ℝ}
    (hp : Function.Periodic γ turn) (hw : Function.Periodic w turn)
    (hc : Continuous w) (hpos : ∀ t, 0 < w t)
    (hd : ∀ t, HasDerivAt γ ((w t)⁻¹ • V (γ t)) t)
    (hmin : ∀ s ∈ Ioo 0 turn, γ s ≠ γ 0) :
    OrbitAt V (γ 0) (∫ θ in (0 : ℝ)..turn, (w θ)⁻¹) (range γ) := by
  obtain ⟨a, hinv, ha, hshift⟩ := existsAngle hw hc hpos
  have ha0 : a 0 = 0 := by simpa only [intervalIntegral.integral_same] using hinv 0
  refine ⟨γ ∘ a, ?_, by simp only [Function.comp_apply, ha0], ?_, a.surjective.range_comp γ⟩
  · intro t
    simpa only [Function.comp_apply, smul_smul, mul_inv_cancel₀ (hpos (a t)).ne', one_smul]
      using (hd (a t)).scomp t (ha t)
  · refine ⟨?_, ?_, ?_⟩
    · rw [← a.lt_iff_lt, ha0, hinv]
      exact two_pi_pos
    · intro t
      simp only [Function.comp_apply, hshift, hp (a t)]
    · intro s hs
      have hleft := a.strictMono hs.1
      have hright := a.strictMono hs.2
      rw [ha0] at hleft
      rw [hinv] at hright
      simpa only [Function.comp_apply, ha0] using hmin (a s) ⟨hleft, hright⟩

/-- Clockwise polar coordinates with angle zero on the negative horizontal axis. -/
def clockwise (r : ℝ → ℝ) (θ : ℝ) : Plane := (-r θ * cos θ, r θ * sin θ)

@[simp] theorem clockwise_zero (r : ℝ → ℝ) : clockwise r 0 = (-r 0, 0) := by
  simp [clockwise]

theorem clockwise_periodic {r : ℝ → ℝ} (hp : Function.Periodic r turn) :
    Function.Periodic (clockwise r) turn := by
  intro θ
  unfold clockwise
  rw [hp θ, turn, cos_add_two_pi, sin_add_two_pi]

/-- On the horizontal axis the sign of the first coordinate selects one of
the two possible cosine values. -/
theorem cos_eq_one_of_negAxis {r : ℝ → ℝ} {θ : ℝ} (hr : 0 < r θ)
    (hy : (clockwise r θ).2 = 0) (hx : (clockwise r θ).1 < 0) : cos θ = 1 := by
  change r θ * sin θ = 0 at hy
  change -r θ * cos θ < 0 at hx
  have hs := (mul_eq_zero.mp hy).resolve_left hr.ne'
  refine (Real.sin_eq_zero_iff_cos_eq.mp hs).resolve_right ?_
  intro h
  rw [h, mul_neg_one, neg_neg] at hx
  exact hr.not_ge hx.le

theorem exists_int_mul_turn_of_negAxis {r : ℝ → ℝ} {θ : ℝ} (hr : 0 < r θ)
    (hy : (clockwise r θ).2 = 0) (hx : (clockwise r θ).1 < 0) :
    ∃ n : ℤ, (n : ℝ) * turn = θ :=
  (Real.cos_eq_one_iff θ).mp (cos_eq_one_of_negAxis hr hy hx)

/-- Any quantity of period one turn has its initial value at a negative-axis hit. -/
theorem periodic_eq_at_zero_of_negAxis {α : Type*} {f : ℝ → α} {r : ℝ → ℝ} {θ : ℝ}
    (hf : Function.Periodic f turn) (hr : 0 < r θ)
    (hy : (clockwise r θ).2 = 0) (hx : (clockwise r θ).1 < 0) : f θ = f 0 := by
  obtain ⟨n, hn⟩ := exists_int_mul_turn_of_negAxis hr hy hx
  rw [← hn, hf.int_mul_eq]

/-- Positive radius excludes a return to the initial point during the open turn. -/
theorem clockwise_no_return {r : ℝ → ℝ} (hr : ∀ θ, 0 < r θ) :
    ∀ θ ∈ Ioo 0 turn, clockwise r θ ≠ clockwise r 0 := by
  intro θ hθ he
  rw [clockwise_zero] at he
  have hy : (clockwise r θ).2 = 0 := congrArg Prod.snd he
  have hx : (clockwise r θ).1 < 0 := by
    rw [he]
    exact neg_neg_of_pos (hr 0)
  have hcos := cos_eq_one_of_negAxis (hr θ) hy hx
  have hlo := (neg_lt_zero.mpr two_pi_pos).trans hθ.1
  exact hθ.1.ne' ((Real.cos_eq_one_iff_of_lt_of_lt hlo hθ.2).mp hcos)

/-- The range of a periodic positive-radius path meets the negative axis
at precisely the point specified by the initial radius. -/
theorem negAxis_mem_range_iff {r : ℝ → ℝ} (hr : ∀ θ, 0 < r θ)
    (hp : Function.Periodic (clockwise r) turn) {x : ℝ} (hx : 0 < x) :
    (-x, 0) ∈ range (clockwise r) ↔ x = r 0 := by
  constructor
  · rintro ⟨θ, he⟩
    have hy : (clockwise r θ).2 = 0 := congrArg Prod.snd he
    have hx' : (clockwise r θ).1 < 0 := by
      rw [he]
      exact neg_neg_of_pos hx
    have h := periodic_eq_at_zero_of_negAxis hp (hr θ) hy hx'
    rw [he, clockwise_zero] at h
    exact neg_injective (congrArg Prod.fst h)
  · rintro rfl
    exact ⟨0, clockwise_zero r⟩

/-- The initial radius is determined by the range. Only the second path
needs to be periodic, and only the initial radius of the first is used. -/
theorem radius_eq_of_range_eq {r₁ r₂ : ℝ → ℝ} (hr₁ : 0 < r₁ 0) (hr₂ : ∀ θ, 0 < r₂ θ)
    (hp₂ : Function.Periodic (clockwise r₂) turn)
    (he : range (clockwise r₁) = range (clockwise r₂)) : r₁ 0 = r₂ 0 := by
  apply (negAxis_mem_range_iff hr₂ hp₂ hr₁).mp
  rw [← he]
  exact ⟨0, clockwise_zero r₁⟩

/-- One turn of a positive periodic radial graph gives the least period
of the trajectory parametrized by its angular speed. -/
theorem orbitOfClockwise {V : Field} {r w : ℝ → ℝ}
    (hp : Function.Periodic r turn) (hr : ∀ θ, 0 < r θ)
    (hw : Function.Periodic w turn) (hc : Continuous w) (hpos : ∀ θ, 0 < w θ)
    (hd : ∀ θ, HasDerivAt (clockwise r) ((w θ)⁻¹ • V (clockwise r θ)) θ) :
    OrbitAt V (-r 0, 0) (∫ θ in (0 : ℝ)..turn, (w θ)⁻¹) (range (clockwise r)) := by
  simpa only [clockwise_zero] using
    orbitOfAngle (clockwise_periodic hp) hw hc hpos hd (clockwise_no_return hr)

end Periodic.Clock
