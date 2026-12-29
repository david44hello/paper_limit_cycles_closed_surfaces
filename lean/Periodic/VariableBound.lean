-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Stability
@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Periodic

namespace Stability
open MeasureTheory

variable {a b : ℝ} {f : ℝ → ℝ}

private theorem primitive_continuous (hab : a < b) (hc : ContinuousOn f (Icc a b)) :
    ContinuousOn (fun t => ∫ s in a..t, f s) (Icc a b) := by
  have hi : IntegrableOn f (uIcc a b) := by rw [uIcc_of_le hab.le]; exact hc.integrableOn_Icc
  simpa only [uIcc_of_le hab.le] using intervalIntegral.continuousOn_primitive_interval hi

private theorem primitive_derivative (hc : ContinuousOn f (Icc a b))
    {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (fun u => ∫ s in a..u, f s) (f t) t := by
  have hmem := Icc_mem_nhds ht.1 ht.2
  exact intervalIntegral.integral_hasDerivAt_right
    ((hc.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
    ((hc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht) (hc.continuousAt hmem)

private theorem decreasing {D : ℝ → ℝ} (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (D t) t)
    (hn : ∀ t ∈ Ioo a b, D t ≤ 0) : ∀ t ∈ Icc a b, f t ≤ f a := by
  have hanti : AntitoneOn f (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc ..) hc ?_ ?_
    · rw [interior_Icc]
      exact fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hd t ht).deriv]
      exact hn t ht
  exact fun t ht => hanti (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1

private theorem integral_head (_hab : a < b) (hc : ContinuousOn f (Icc a b))
    (hn : ∀ t ∈ Icc a b, 0 ≤ f t) {t : ℝ} (ht : t ∈ Icc a b) :
    (∫ s in a..t, f s) ≤ ∫ s in a..b, f s := by
  have h₁ : IntervalIntegrable f volume a t :=
    (hc.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have h₂ : IntervalIntegrable f volume t b :=
    (hc.mono (Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg ht.2
    (fun s hs => hn s (Icc_subset_Icc_left ht.1 hs)))

/-- A scalar Gronwall estimate with an integrable time-dependent coefficient. -/
theorem variable_bound {M : ℝ} {K w e : ℝ → ℝ} (hab : a < b)
    (hc : ContinuousOn K (Icc a b)) (hn : ∀ t ∈ Icc a b, 0 ≤ K t)
    (hm : (∫ t in a..b, K t) ≤ M) (he : ContinuousOn e (Icc a b))
    (hp : ∀ t ∈ Icc a b, 0 ≤ e t) (hw : DifferentiableOn ℝ w (Icc a b))
    (hd : ∀ t ∈ Ioo a b, |deriv w t| ≤ K t * |w t| + e t) :
    ∀ t ∈ Icc a b, |w t| ≤ (|w a| + ∫ s in a..b, e s) * exp M := by
  let F := fun t => K t * |w t| + e t
  let Y := fun t => |w a| + ∫ s in a..t, F s
  have hf : ContinuousOn F (Icc a b) := (hc.mul hw.continuousOn.abs).add he
  have hy : ContinuousOn Y (Icc a b) := continuousOn_const.add (primitive_continuous hab hf)
  have hy' (t) (ht : t ∈ Ioo a b) : HasDerivAt Y (F t) t :=
    (primitive_derivative hf ht).const_add _
  have hw' (t) (ht : t ∈ Ioo a b) : HasDerivAt w (deriv w t) t :=
    (hw.differentiableAt (Icc_mem_nhds ht.1 ht.2)).hasDerivAt
  have hya : Y a = |w a| := by simp [Y]
  have hwy (t) (ht : t ∈ Icc a b) : |w t| ≤ Y t := by
    have up := decreasing (hw.continuousOn.sub hy)
      (fun s hs => (hw' s hs).sub (hy' s hs))
      (fun s hs => sub_nonpos.mpr (abs_le.mp (hd s hs)).2) t ht
    have lo := decreasing (hw.continuousOn.neg.sub hy)
      (fun s hs => (hw' s hs).neg.sub (hy' s hs))
      (fun s hs => sub_nonpos.mpr (neg_le.mp (abs_le.mp (hd s hs)).1)) t ht
    simp only [Pi.neg_apply,Pi.sub_apply,hya] at up lo
    exact abs_le.mpr ⟨by linarith [neg_le_abs (w a)],by linarith [le_abs_self (w a)]⟩
  let B := fun t => ∫ s in a..t, K s
  have hB : ContinuousOn B (Icc a b) := primitive_continuous hab hc
  have hB0 (t) (ht : t ∈ Icc a b) : 0 ≤ B t :=
    intervalIntegral.integral_nonneg ht.1 (fun s hs => hn s (Icc_subset_Icc_right ht.2 hs))
  let G := fun t => Y t * exp (-B t) - ∫ s in a..t, e s
  have hG : ContinuousOn G (Icc a b) :=
    (hy.mul (Real.continuous_exp.comp_continuousOn hB.neg)).sub (primitive_continuous hab he)
  have hG' (t) (ht : t ∈ Ioo a b) : HasDerivAt G
      (F t * exp (-B t) + Y t * (exp (-B t) * -K t) - e t) t :=
    ((hy' t ht).mul (primitive_derivative hc ht).neg.exp).sub (primitive_derivative he ht)
  have hmon := decreasing hG hG' (by
    intro t ht
    have hu := Ioo_subset_Icc_self ht
    have hl := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hwy t hu) (hn t hu))
      (exp_pos (-B t)).le
    have hle := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hB0 t hu)))
      (hp t hu)
    unfold F
    linarith)
  intro t ht
  have hyb := hmon t ht
  have hzero : G a = |w a| := by simp [G,B,hya]
  rw [hzero] at hyb
  change Y t * exp (-B t) - (∫ s in a..t, e s) ≤ _ at hyb
  rw [exp_neg, ← div_eq_mul_inv] at hyb
  have hle := (div_le_iff₀ (exp_pos (B t))).mp (sub_le_iff_le_add.mp hyb)
  exact (hwy t ht).trans (hle.trans (mul_le_mul
    (add_le_add_right (integral_head hab he hp ht) _)
    (exp_le_exp.mpr ((integral_head hab hc hn ht).trans hm))
    (exp_pos _).le (add_nonneg (abs_nonneg _) (intervalIntegral.integral_nonneg hab.le hp))))
end Stability

end Periodic
