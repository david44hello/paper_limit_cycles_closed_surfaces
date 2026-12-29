-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
public import Periodic.Transfer

@[expose] public section
noncomputable section

open Real Set Filter Topology Metric
open scoped NNReal

namespace Periodic.Stability
namespace FirstDerivative

variable {a b r ε : ℝ} {f : Scalar} {u : ℝ → ℝ}

/-- Joint continuity along the graph controls the oscillation of the spatial
derivative on a uniform tube. Smoothness is only needed at times in the interval. -/
private theorem uniform_tube (hu : Ready f a b u) (hε : 0 < ε) :
    ∃ r > 0, ∀ t ∈ Icc a b, ∀ x, |x - u t| ≤ r →
      Smooth f t x ∧ |dx f t x - dx f t (u t)| < ε := by
  let graph : ℝ → Plane := fun t => (t, u t)
  let good := {p : Plane | p ∈ Icc a b ×ˢ univ →
    Smooth f p.1 p.2 ∧ |dx f p.1 p.2 - dx f p.1 (u p.1)| < ε}
  have hc : ContinuousOn graph (Icc a b) :=
    continuousOn_id.prodMk fun t ht => (hu.1 t ht).continuousAt.continuousWithinAt
  have hsub : graph '' Icc a b ⊆ interior good := by
    rintro _ ⟨t, ht, rfl⟩
    have hd := (ready_smooth hu ht).2.1
    have hg : ContinuousAt (fun p : Plane => (p.1, u p.1)) (graph t) :=
      continuousAt_fst.prodMk ((hu.1 t ht).continuousAt.comp continuousAt_fst)
    have he : ContinuousAt (fun p : Plane => |dx f p.1 p.2 - dx f p.1 (u p.1)|)
        (graph t) := (hd.sub (hd.comp_of_eq hg rfl)).abs
    have hsmall : ∀ᶠ p : Plane in 𝓝 (graph t), |dx f p.1 p.2 - dx f p.1 (u p.1)| < ε :=
      he.eventually (gt_mem_nhds (by simpa [graph] using hε))
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [eventually_nhdsWithin_iff.mp (hu.2 t ht), hsmall] with p hp h
    exact fun htime => ⟨hp htime, h⟩
  obtain ⟨r, hr, hnear⟩ :=
    (isCompact_Icc.image_of_continuousOn hc).exists_cthickening_subset_open isOpen_interior hsub
  refine ⟨r, hr, fun t ht x hx => ?_⟩
  have hdist : dist (t, x) (graph t) ≤ r := by
    simpa [graph, Prod.dist_eq, Real.dist_eq, hr.le] using hx
  exact interior_subset (hnear (mem_cthickening_of_dist_le _ _ _ _ ⟨t, ht, rfl⟩ hdist))
    ⟨ht, mem_univ _⟩

/-- Gronwall's estimate with constant coefficient and constant forcing. -/
private theorem constant_bound {K D : ℝ} {w : ℝ → ℝ} (hab : a < b)
    (hK : 0 ≤ K) (hD : 0 ≤ D) (hw : DifferentiableOn ℝ w (Icc a b))
    (hd : ∀ t ∈ Ioo a b, |deriv w t| ≤ K * |w t| + D) :
    ∀ t ∈ Icc a b, |w t| ≤ (|w a| + (b - a) * D) * exp ((b - a) * K) := by
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using
    variable_bound (K := fun _ => K) (e := fun _ => D) hab continuousOn_const
      (fun _ _ => hK) le_rfl continuousOn_const (fun _ _ => hD) hw hd

variable {K : ℝ≥0}

/-- In displacement coordinates the zero solution is stationary. Clipping the
displacement gives a bounded field, and clipping time allows two-sided
derivatives at the original endpoints. Gronwall keeps small solutions inside. -/
private theorem small_solution {g : Scalar} (hab : a < b) (hr : 0 < r)
    (hzero : ∀ t ∈ Icc a b, g t 0 = 0)
    (hc : ∀ y ∈ Icc (-r) r, ContinuousOn (fun t => g t y) (Icc a b))
    (hlip : ∀ t ∈ Icc a b, LipschitzOnWith K (g t) (Icc (-r) r))
    {z : ℝ} (hz : |z| * exp ((b - a) * K) < r) :
    ∃ w, Solves g a b w ∧ w a = z ∧
      ∀ t ∈ Icc a b, |w t| ≤ |z| * exp ((b - a) * K) := by
  have hrr := neg_le_self hr.le
  have h₀ : (0 : ℝ) ∈ Icc (-r) r := ⟨neg_nonpos.mpr hr.le, hr.le⟩
  let clip : ℝ → ℝ := fun y => projIcc (-r) r hrr y
  have hclip (y : ℝ) : clip y ∈ Icc (-r) r := (projIcc (-r) r hrr y).property
  have hproj : LipschitzWith 1 clip := by
    simpa only [one_mul] using! (LipschitzWith.subtypeVal _).comp (LipschitzWith.projIcc hrr)
  let τ : ℝ → ℝ := fun t => projIcc a b hab.le t
  have hτ (t : ℝ) : τ t ∈ Icc a b := (projIcc a b hab.le t).property
  have cτ : Continuous τ := continuous_subtypeVal.comp continuous_projIcc
  let G : Scalar := fun t y => g (τ t) (clip y)
  have hG (t y : ℝ) : |G t y| ≤ K * |clip y| := by
    simpa only [G, Real.dist_eq, hzero _ (hτ t), sub_zero] using
      (hlip _ (hτ t)).dist_le_mul _ (hclip y) _ h₀
  have hlo : a - 1 < a := sub_lt_self _ zero_lt_one
  have hhi : b < b + 1 := lt_add_one _
  let t₀ : Icc (a - 1) (b + 1) := ⟨a, hlo.le, hab.le.trans hhi.le⟩
  let L := ((K : ℝ) * r).toNNReal
  let R := ((L : ℝ) * max (b + 1 - a) (a - (a - 1))).toNNReal
  have hpic : IsPicardLindelof G t₀ z R 0 L K := by
    refine ⟨fun t _ => ?_, fun y _ => ?_, fun t _ y _ => ?_, ?_⟩
    · simpa only [mul_one] using! (hlip _ (hτ t)).comp hproj.lipschitzOnWith (fun y _ => hclip y)
    · exact ((hc _ (hclip y)).comp_continuous cτ hτ).continuousOn
    · rw [Real.norm_eq_abs]
      exact (hG t y).trans ((mul_le_mul_of_nonneg_left (abs_le.mpr (hclip y)) K.2).trans
        (le_coe_toNNReal _))
    · rw [NNReal.coe_zero, sub_zero]
      exact le_coe_toNNReal _
  obtain ⟨w, hw₀, hw⟩ := hpic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  change w a = z at hw₀
  have hd (t) (ht : t ∈ Icc a b) : HasDerivAt w (G t (w t)) t := by
    have hl := hlo.trans_le ht.1
    have hr' := ht.2.trans_lt hhi
    exact (hw t ⟨hl.le, hr'.le⟩).hasDerivAt (Icc_mem_nhds hl hr')
  have hdiff : DifferentiableOn ℝ w (Icc a b) :=
    fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
  have hb (t) (ht : t ∈ Ioo a b) : |deriv w t| ≤ K * |w t| + 0 := by
    rw [(hd t (Ioo_subset_Icc_self ht)).deriv, add_zero]
    refine (hG t _).trans (mul_le_mul_of_nonneg_left ?_ K.2)
    have hfix : clip 0 = 0 := by simp only [clip, projIcc_of_mem hrr h₀]
    simpa only [Real.dist_eq, hfix, sub_zero, NNReal.coe_one, one_mul] using
      hproj.dist_le_mul (w t) 0
  have hbound := constant_bound hab K.2 le_rfl hdiff hb
  simp only [hw₀, mul_zero, add_zero] at hbound
  refine ⟨w, fun t ht => ?_, hw₀, hbound⟩
  have hmem : w t ∈ Icc (-r) r := abs_le.mp ((hbound t ht).trans hz.le)
  simpa only [G, τ, clip, projIcc_of_mem hab.le ht, projIcc_of_mem hrr hmem] using hd t ht

/-- Extend the coefficient by its endpoint values to differentiate the
exponential of its primitive on the whole closed interval. -/
private theorem linear_solution {A : ℝ → ℝ} (hab : a < b)
    (hc : ContinuousOn A (Icc a b)) (z : ℝ) :
    ∃ v : ℝ → ℝ, v a = z ∧ v b = z * exp (∫ t in a..b, A t) ∧
      ∀ t ∈ Icc a b, HasDerivAt v (A t * v t) t := by
  let B : ℝ → ℝ := fun t => A (projIcc a b hab.le t)
  have hB : Continuous B := hc.comp_continuous
    (continuous_subtypeVal.comp continuous_projIcc) (fun t => (projIcc a b hab.le t).property)
  have heq : EqOn B A (Icc a b) := by
    intro t ht
    simp only [B, projIcc_of_mem hab.le ht]
  let P := fun t => ∫ s in a..t, B s
  refine ⟨fun t => z * exp (P t), by simp [P], ?_, fun t ht => ?_⟩
  · have hi : P b = ∫ s in a..b, A s :=
      intervalIntegral.integral_congr (by rwa [uIcc_of_le hab.le])
    rw [← hi]
  · have hd : HasDerivAt P (B t) t := intervalIntegral.integral_hasDerivAt_right
      (hB.intervalIntegrable _ _) hB.aestronglyMeasurable.stronglyMeasurableAtFilter hB.continuousAt
    rw [← heq ht, mul_comm (B t), mul_assoc]
    exact hd.exp.const_mul z

/-- An additive defect bounded by D in the variational equation contributes
at most the integrated defect times the Gronwall factor at the endpoint. -/
private theorem linear_error {A w : ℝ → ℝ} {D : ℝ} (hab : a < b)
    (hc : ContinuousOn A (Icc a b)) (hK : ∀ t ∈ Icc a b, |A t| ≤ K)
    (hD : 0 ≤ D) (hw : ∀ t ∈ Icc a b, DifferentiableAt ℝ w t)
    (hd : ∀ t ∈ Icc a b, |deriv w t - A t * w t| ≤ D) :
    |w b - w a * exp (∫ t in a..b, A t)| ≤ (b - a) * D * exp ((b - a) * K) := by
  obtain ⟨v, ha, hb, hv⟩ := linear_solution hab hc (w a)
  have hdiff : DifferentiableOn ℝ (w - v) (Icc a b) := fun t ht =>
    ((hw t ht).sub (hv t ht).differentiableAt).differentiableWithinAt
  have hineq (t) (ht : t ∈ Ioo a b) : |deriv (w - v) t| ≤ K * |(w - v) t| + D := by
    have hs := Ioo_subset_Icc_self ht
    rw [((hw t hs).hasDerivAt.sub (hv t hs)).deriv, Pi.sub_apply,
      show deriv w t - A t * v t = A t * (w t - v t) + (deriv w t - A t * w t) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ (hd t hs))
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hK t hs) (abs_nonneg _)
  simpa only [Pi.sub_apply, ha, hb, sub_self, abs_zero, zero_add] using!
    constant_bound hab K.2 hD hdiff hineq b (right_mem_Icc.mpr hab.le)

/-- Apply the mean value theorem to the displacement field and then to its
difference from the linear part. Both estimates use only its first derivative. -/
private theorem fiber_estimates {g d : ℝ → ℝ} {A : ℝ} (hr : 0 < r)
    (hzero : g 0 = 0) (hK : |A| + ε ≤ K)
    (hd : ∀ x ∈ Icc (-r) r, HasDerivAt g (d x) x ∧ |d x - A| ≤ ε) :
    LipschitzOnWith K g (Icc (-r) r) ∧
      ∀ x ∈ Icc (-r) r, |g x - A * x| ≤ ε * |x| := by
  have hc : Convex ℝ (Icc (-r) r) := convex_Icc ..
  constructor
  · apply hc.lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun x hx => (hd x hx).1.hasDerivWithinAt)
    intro x hx
    apply NNReal.coe_le_coe.mp
    rw [coe_nnNorm, Real.norm_eq_abs]
    calc
      |d x| = |A + (d x - A)| := by rw [add_sub_cancel]
      _ ≤ |A| + |d x - A| := abs_add_le _ _
      _ ≤ K := (add_le_add le_rfl (hd x hx).2).trans hK
  · have hlin (x) (hx : x ∈ Icc (-r) r) :
        HasDerivWithinAt (fun y => g y - A * y) (d x - A) (Icc (-r) r) x := by
      simpa only [mul_one] using!
        ((hd x hx).1.sub ((hasDerivAt_id' x).const_mul A)).hasDerivWithinAt (s := Icc (-r) r)
    intro x hx
    have h₀ : (0 : ℝ) ∈ Icc (-r) r := ⟨neg_nonpos.mpr hr.le, hr.le⟩
    simpa only [Real.norm_eq_abs, hzero, mul_zero, sub_zero] using
      hc.norm_image_sub_le_of_norm_hasDerivWithin_le hlin
        (fun y hy => (Real.norm_eq_abs _).trans_le (hd y hy).2) h₀ hx

/-- A solution of the displacement equation strictly inside the tube
translates to a regular solution of the original equation. -/
private theorem ready_shift {w : ℝ → ℝ} (hu : Ready f a b u)
    (hs : ∀ t ∈ Icc a b, ∀ x, |x - u t| ≤ r → Smooth f t x)
    (hw : Solves (fun t x => f t (u t + x) - f t (u t)) a b w)
    (hclose : ∀ t ∈ Icc a b, |w t| < r) : Ready f a b (u + w) := by
  constructor
  · intro t ht
    simpa only [Pi.add_apply, add_sub_cancel] using (hu.1 t ht).add (hw t ht)
  intro t ht
  have hc : ContinuousAt (fun p : Plane => |p.2 - u p.1|) (t, (u + w) t) :=
    (continuousAt_snd.sub ((hu.1 t ht).continuousAt.comp continuousAt_fst)).abs
  have hnear : ∀ᶠ p : Plane in 𝓝 (t, (u + w) t), |p.2 - u p.1| < r :=
    hc.eventually (gt_mem_nhds (by
      simpa only [Pi.add_apply, add_sub_cancel_left] using hclose t ht))
  filter_upwards [self_mem_nhdsWithin, hnear.filter_mono nhdsWithin_le_nhds] with p hp h
  exact hs p.1 hp.1 p.2 h.le

/-- For fixed K the error coefficient is proportional to the oscillation ε.
Only the size of the neighborhood of initial values depends on the tube radius. -/
private theorem terminal_error (hab : a < b) (hu : Ready f a b u) (hε : 0 < ε)
    (hK : ∀ t ∈ Icc a b, |dx f t (u t)| + ε ≤ K) :
    ∀ᶠ y in 𝓝 (u a),
      |terminalMap f a b y - terminalMap f a b (u a) - (y - u a) * exp (logDerivative f a b u)| ≤
        ε * ((b - a) * exp ((b - a) * K) ^ 2) * |y - u a| := by
  obtain ⟨r, hr, htube⟩ := uniform_tube hu hε
  let A := fun t => dx f t (u t)
  let g := fun t x => f t (u t + x) - f t (u t)
  have hzero (t : ℝ) : g t 0 = 0 := by simp [g]
  have hf (t) (ht : t ∈ Icc a b) (x) (hx : x ∈ Icc (-r) r) :=
    htube t ht (u t + x) (by rw [add_sub_cancel_left]; exact abs_le.mpr hx)
  have hc (x) (hx : x ∈ Icc (-r) r) : ContinuousOn (fun t => g t x) (Icc a b) := by
    intro t ht
    have hcu := (hu.1 t ht).continuousAt
    exact (((hf t ht x hx).1.1.comp₂ continuousAt_id (hcu.add continuousAt_const)).sub
      ((ready_smooth hu ht).1.comp₂ continuousAt_id hcu)).continuousWithinAt
  have hest (t) (ht : t ∈ Icc a b) : LipschitzOnWith K (g t) (Icc (-r) r) ∧
      ∀ x ∈ Icc (-r) r, |g t x - A t * x| ≤ ε * |x| := by
    refine fiber_estimates (d := fun x => dx f t (u t + x)) hr (hzero t) (hK t ht) ?_
    intro x hx
    refine ⟨?_, (hf t ht x hx).2.le⟩
    have hd := ((hf t ht x hx).1.2.2.differentiableAt (by norm_num)).hasDerivAt
    have hadd := (hasDerivAt_id' x).const_add (u t)
    simpa only [g, dx, Function.comp_def, mul_one] using!
      (hd.comp_of_eq x hadd rfl).sub_const (f t (u t))
  let E := exp ((b - a) * K)
  have hnear : ∀ᶠ y in 𝓝 (u a), |y - u a| * E < r :=
    ((continuousAt_id.sub continuousAt_const).abs.mul continuousAt_const).eventually
      (gt_mem_nhds (by simpa using hr))
  filter_upwards [hnear] with y hy
  obtain ⟨w, hw, ha, hbound⟩ := small_solution hab hr (fun t _ => hzero t) hc
    (fun t ht => (hest t ht).1) hy
  have hclose (t) (ht : t ∈ Icc a b) := (hbound t ht).trans_lt hy
  have hv := ready_shift hu (fun t ht x hx => (htube t ht x hx).1) hw hclose
  have hterminal : terminalMap f a b y = u b + w b := by
    simpa only [Pi.add_apply, ha, add_sub_cancel] using ready_unique hab hv
  have hd (t) (ht : t ∈ Icc a b) :
      |deriv w t - A t * w t| ≤ ε * (|y - u a| * E) := by
    rw [(hw t ht).deriv]
    exact ((hest t ht).2 _ (abs_le.mp (hclose t ht).le)).trans
      (mul_le_mul_of_nonneg_left (hbound t ht) hε.le)
  have hA (t) (ht : t ∈ Icc a b) : |A t| ≤ K :=
    (le_add_of_nonneg_right hε.le).trans (hK t ht)
  have herr := linear_error hab hu.dx_cont hA (by unfold E; positivity)
    (fun t ht => (hw t ht).differentiableAt) hd
  rw [ha] at herr
  rw [hterminal, ready_unique hab hu, add_sub_cancel_left]
  unfold logDerivative
  refine herr.trans_eq ?_
  unfold E
  ring

end FirstDerivative

/-- Along a regular scalar solution the derivative of the terminal value with
respect to the initial value is the exponential of the integrated spatial derivative. -/
theorem first_variation : FirstVariation := by
  intro f a b hab u hu
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hu.dx_cont
  -- Leave a fixed margin for the oscillation of the derivative off the graph.
  let K := (C + 1).toNNReal
  let L := (b - a) * exp ((b - a) * K) ^ 2
  have hL : 0 < L := mul_pos (sub_pos.mpr hab) (sq_pos_of_pos (exp_pos _))
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  let ε := min 1 (c / L)
  have hε : 0 < ε := lt_min zero_lt_one (div_pos hc hL)
  have hK (t) (ht : t ∈ Icc a b) : |dx f t (u t)| + ε ≤ K := by
    rw [← Real.norm_eq_abs]
    exact (add_le_add (hC t ht) (min_le_left _ _)).trans (le_coe_toNNReal _)
  have hsmall : ε * L ≤ c := (le_div_iff₀ hL).mp (min_le_right _ _)
  filter_upwards [FirstDerivative.terminal_error hab hu hε hK] with y hy
  simp only [smul_eq_mul, Real.norm_eq_abs]
  exact hy.trans (mul_le_mul_of_nonneg_right hsmall (abs_nonneg _))

end Periodic.Stability
