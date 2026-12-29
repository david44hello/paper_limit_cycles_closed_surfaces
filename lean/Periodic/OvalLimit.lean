-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
public import Periodic.PolygonFlow
@[expose] public section
noncomputable section

/-!
# From the polygon to its interior ovals

The scalar variable is independent of the level and the side parameter.
Thus each scalar derivative of the equation on an oval pairs the corresponding
derivative of the one-form with the same bounded velocity.
-/

open Set Filter Topology
open scoped ContDiff

namespace Periodic.PolygonFlow
open Periodic.Polygon PolygonData Corner Rays Oval

variable {k p b c : ℕ} {P B C : System k}

private theorem incident_ne (F : Frame k) {i : Fin k} {t x : ℝ}
    (hx : incident F B C i t x) : B i t x ≠ 0 ∧ C i t x ≠ 0 := by
  have h : 0 < B i t x * C i t x := by
    simpa only [F.s_p] using hx i (F.L_p i t)
  exact ⟨left_ne_zero_of_mul h.ne', right_ne_zero_of_mul h.ne'⟩

/-- For each side either its equation stays nonzero or its sign test stays
strict. There are only finitely many tests, including at a vertex. -/
private theorem regular_plain (F : Frame k) (hp : ∀ i, Deg k p (P i))
    (hb : ∀ i, Deg k b (B i)) (hc : ∀ i, Deg k c (C i)) :
    Regular (plain P B) (incident F B C) := by
  intro i t _ x hx
  refine ⟨(contDiff_of_deg (hp i) 2).contDiffAt.div (contDiff_of_deg (hb i) 2).contDiffAt
    (incident_ne F hx).1, ?_⟩
  apply Eventually.filter_mono nhdsWithin_le_nhds
  unfold incident IncidentPositive
  apply eventually_all.mpr
  intro j
  have ha (a : Polygon.Affine) :
      Continuous (fun q : Plane => a (F.p i q.1).1 (F.p i q.1).2) := by
    unfold Polygon.Affine.eval dot Frame.p
    fun_prop
  by_cases hj : F.L j (F.p i t).1 (F.p i t).2 = 0
  · have hs := (ha (F.s j)).prodMk continuous_snd
    have hB := (contDiff_of_deg (hb j) 2).continuous.comp hs
    have hC := (contDiff_of_deg (hc j) 2).continuous.comp hs
    exact ((hB.mul hC).continuousAt.eventually (lt_mem_nhds (hx j hj))).mono
      fun _ h _ => h
  · exact ((ha (F.L j)).continuousAt.eventually_ne hj).mono fun _ h he => (h he).elim

private theorem abs_dot_le {a v : Plane} {M S : ℝ} (ha : ‖a‖ ≤ M) (hv : ‖v‖ ≤ S) :
    |dot a v| ≤ M * S + M * S := by
  rw [dot]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
    exact mul_le_mul ((norm_fst_le a).trans ha) ((norm_fst_le v).trans hv)
      (norm_nonneg _) ((norm_nonneg _).trans ha)
  · rw [abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
    exact mul_le_mul ((norm_snd_le a).trans ha) ((norm_snd_le v).trans hv)
      (norm_nonneg _) ((norm_nonneg _).trans ha)

private theorem deriv_dot_const {a : ℝ → Plane} {x : ℝ} (ha : DifferentiableAt ℝ a x)
    (v : Plane) : deriv (fun r => dot (a r) v) x = dot (deriv a x) v := by
  have h := ((dotMap v).hasFDerivAt (x := a x)).comp_hasDerivAt x ha.hasDerivAt
  simpa only [Function.comp_def, dotMap_apply, dot, mul_comm v.1, mul_comm v.2] using h.deriv

private theorem deriv_deriv_dot_const {a : ℝ → Plane} {x : ℝ} (ha : ContDiffAt ℝ 2 a x)
    (v : Plane) :
    deriv (deriv (fun r => dot (a r) v)) x = dot (deriv (deriv a) x) v := by
  have he : deriv (fun r => dot (a r) v) =ᶠ[𝓝 x] fun r => dot (deriv a r) v :=
    (ha.eventually (by norm_num)).mono fun _ h =>
      deriv_dot_const (h.differentiableAt (by norm_num)) v
  have hd : ContDiffAt ℝ 1 (deriv a) x := ha.derivWithin (by norm_num)
  exact he.deriv_eq.trans (deriv_dot_const hd.differentiableAt_one v)

private theorem tendsto_dot {ι : Type*} {l : Filter ι} {a v : ι → Plane} {A V : Plane}
    (ha : Tendsto a l (𝓝 A)) (hv : Tendsto v l (𝓝 V)) :
    Tendsto (fun q => dot (a q) (v q)) l (𝓝 (dot A V)) :=
  (ha.fst_nhds.mul hv.fst_nhds).add (ha.snd_nhds.mul hv.snd_nhds)

private theorem smooth_sideTerm (F : Frame k) (hp : ∀ i, Deg k p (P i))
    (hc : ∀ i, Deg k c (C i)) (j : Fin k) (q : Plane × ℝ) :
    ContDiffAt ℝ 2 (Function.uncurry (sideTerm F.L F.s P C j)) q := by
  have hs : ContDiffAt ℝ 2 (fun a : Plane × ℝ => (F.s j a.1.1 a.1.2, a.2)) q := by
    unfold Polygon.Affine.eval dot
    fun_prop
  have hw := (contDiff_of_deg (deg_W F.L j) 2).contDiffAt.comp q contDiffAt_fst
  exact (hw.mul ((contDiff_of_deg (hc j) 2).contDiffAt.comp q hs)).mul
    ((contDiff_of_deg (hp j) 2).contDiffAt.comp q hs)

/-- At a nonzero denominator the one-form is smooth jointly in the planar
point and the independent scalar argument. -/
private theorem smooth_alpha (F : Frame k) (hp : ∀ i, Deg k p (P i))
    (hb : ∀ i, Deg k b (B i)) (hc : ∀ i, Deg k c (C i)) {y : Plane} {x : ℝ}
    (hD : D F.L F.s B C y x ≠ 0) :
    ContDiffAt ℝ 2 (Function.uncurry (alpha F.L F.s P B C)) (y, x) := by
  have hd : ContDiffAt ℝ 2 (Function.uncurry (D F.L F.s B C)) (y, x) := by
    unfold Function.uncurry D
    exact ContDiffAt.sum fun j _ => smooth_sideTerm F hb hc j _
  have hw : ContDiffAt ℝ 2 (Function.uncurry (Polygon.omega F.L F.s P C)) (y, x) := by
    unfold Function.uncurry Polygon.omega
    exact ContDiffAt.sum fun j _ => (smooth_sideTerm F hp hc j _).smul contDiffAt_const
  exact (hd.inv hD).smul hw

private theorem smooth_oval (F : Frame k) (hp : ∀ i, Deg k p (P i))
    (hb : ∀ i, Deg k b (B i)) (hc : ∀ i, Deg k c (C i)) {i : Fin k} {δ t x : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hx : onOval F B C δ i t x) :
    ContDiffAt ℝ 2 (Function.uncurry (oval F P B C δ i)) (t, x) := by
  have hz : ContDiffAt ℝ 3 (z F i δ) t := by
    have hi : AnalyticAt ℝ (fun r : ℝ => (δ, r)) t := by fun_prop
    have ha := (analyticAt_z F i hx.1 ht).comp_of_eq hi rfl
    exact ha.contDiffAt
  have hv : ContDiffAt ℝ 2 (deriv (z F i δ)) t := hz.derivWithin (by norm_num)
  have hz' : ContDiffAt ℝ 2 (fun q : Plane => (z F i δ q.1, q.2)) (t, x) :=
    ((hz.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).comp (t, x) contDiffAt_fst).prodMk contDiffAt_snd
  have ha := (smooth_alpha F hp hb hc hx.2.ne').comp (t, x) hz'
  have hv' := hv.comp (t, x) contDiffAt_fst
  exact (ha.fst.mul hv'.fst).add (ha.snd.mul hv'.snd)

private abbrev sideNhds (t x : ℝ) : Filter (ℝ × Plane) :=
  𝓝[>] (0 : ℝ) ×ˢ 𝓝[Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)] (t, x)

private theorem eventually_parameters (k : ℕ) (t x : ℝ) :
    ∀ᶠ q in sideNhds t x, q.1 ∈ Ioo 0 (rayWidth k ^ k) ∧ q.2.1 ∈ Icc (0 : ℝ) 1 := by
  have hδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo 0 (rayWidth k ^ k) :=
    Ioo_mem_nhdsGT (pow_pos (rayWidth_pos k) k)
  have ht : ∀ᶠ q in 𝓝[Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)] (t, x), q.1 ∈ Icc (0 : ℝ) 1 :=
    mem_of_superset self_mem_nhdsWithin fun _ h => h.1
  exact (tendsto_fst.eventually hδ).and (tendsto_snd.eventually ht)

/-- Continuity at level zero allows the side parameter and the scalar
argument to vary together, even when the base point is a vertex. -/
private theorem tendsto_oval_args (F : Frame k) (i : Fin k) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    Tendsto (fun q : ℝ × Plane => (z F i q.1 q.2.1, q.2.2)) (sideNhds t x)
      (𝓝[inside F.L ×ˢ univ] (F.p i t, x)) := by
  have hδ : Tendsto Prod.fst (sideNhds t x) (𝓝 (0 : ℝ)) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  have htx : Tendsto Prod.snd (sideNhds t x) (𝓝 (t, x)) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  have hpair : Tendsto (fun q : ℝ × Plane => (q.1, q.2.1)) (sideNhds t x)
      (𝓝[Icc 0 (rayWidth k ^ k) ×ˢ Icc (0 : ℝ) 1] ((0 : ℝ), t)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hδ.prodMk_nhds htx.fst_nhds, ?_⟩
    exact (eventually_parameters k t x).mono fun _ h => ⟨Ioo_subset_Icc_self h.1, h.2⟩
  have hzero : (0 : ℝ) ∈ Icc 0 (rayWidth k ^ k) :=
    ⟨le_rfl, (pow_pos (rayWidth_pos k) k).le⟩
  have hz := ((continuousOn_z F i) (0, t) ⟨hzero, ht⟩).tendsto.comp hpair
  rw [Function.uncurry_apply_pair, z_level_zero F i ht] at hz
  refine tendsto_nhdsWithin_iff.mpr ⟨hz.prodMk_nhds htx.snd_nhds, ?_⟩
  exact (eventually_parameters k t x).mono fun _ h => ⟨z_mem_inside F i h.1 h.2, mem_univ _⟩

/-- Near a vertex the one-form and its scalar derivatives stay bounded
although the limiting polygonal velocity jumps there. -/
private theorem oval_bounds (F : Frame k) (hp : ∀ i, Deg k p (P i))
    (hb : ∀ i, Deg k b (B i)) (hc : ∀ i, Deg k c (C i)) (i : Fin k) (t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) (x : ℝ) (hx : incident F B C i t x) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ q in sideNhds t x,
      onOval F B C q.1 i q.2.1 q.2.2 ∧
      ContDiffAt ℝ 2 (Function.uncurry (oval F P B C q.1 i)) q.2 ∧
      |oval F P B C q.1 i q.2.1 q.2.2| ≤ K ∧
      |deriv (oval F P B C q.1 i q.2.1) q.2.2| ≤ K ∧
      |deriv (deriv (oval F P B C q.1 i q.2.1)) q.2.2| ≤ K := by
  have h₀ := onBoundary_p F i ht
  have hP := sideC2At_of_deg hp F.s (F.p i t, x)
  have hB := sideC2At_of_deg hb F.s (F.p i t, x)
  have hC := sideC2At_of_deg hc F.s (F.p i t, x)
  have hpos := eventually_D_pos h₀ hB.continuousAt hC.continuousAt hx
  obtain ⟨M, hM, hbound⟩ := alpha_deriv_bounds h₀ hP hB hC hx
  obtain ⟨S, hS, hspeed⟩ := exists_uniform_speed_bound F
  have hargs := tendsto_oval_args F i ht x
  refine ⟨M * S + M * S, by positivity, ?_⟩
  filter_upwards [eventually_parameters k t x, hargs.eventually hpos, hargs.eventually hbound]
    with q hq hD ha
  obtain ⟨hs, hval, hfirst, hsecond⟩ := ha
  have ho : onOval F B C q.1 i q.2.1 q.2.2 := ⟨hq.1, hD⟩
  have hv := hspeed i q.1 q.2.1 hq.1 hq.2
  refine ⟨ho, smooth_oval F hp hb hc hq.2 ho, abs_dot_le hval hv, ?_, ?_⟩
  · unfold oval
    rw [deriv_dot_const (hs.differentiableAt (by norm_num))]
    exact abs_dot_le hfirst hv
  · unfold oval
    rw [deriv_deriv_dot_const hs]
    exact abs_dot_le hsecond hv

/-- On an open side the velocity tends to the side vector. Pairing with
the differential of the side coordinate therefore gives a factor of one,
both for the equation and for its first scalar derivative. -/
private theorem tendsto_oval_on_side (F : Frame k) (hp : ∀ i, Deg k p (P i))
    (hb : ∀ i, Deg k b (B i)) (hc : ∀ i, Deg k c (C i)) (i : Fin k) (t : ℝ)
    (ht : t ∈ Ioo (0 : ℝ) 1) (x : ℝ) (hx : incident F B C i t x) :
    Tendsto (fun q : Plane => oval F P B C q.1 i t q.2)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝 x) (𝓝 (plain P B i t x)) ∧
    Tendsto (fun q : Plane => deriv (oval F P B C q.1 i t) q.2)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝 x) (𝓝 (deriv (plain P B i t) x)) := by
  have ht' := Ioo_subset_Icc_self ht
  have hargs : Tendsto (fun q : Plane => (z F i q.1 t, q.2))
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝 x) (𝓝 (F.p i t, x)) :=
    ((tendsto_z F i ht').comp tendsto_fst).prodMk_nhds tendsto_snd
  have hv : Tendsto (fun q : Plane => deriv (z F i q.1) t)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝 x) (𝓝 (F.b i - F.a i)) :=
    (tendsto_deriv_z_t F i ht).comp tendsto_fst
  have hi := F.L_p i t
  have hL := fun j hj => (F.L_p_pos i j ht hj).ne'
  have hP := sideC2At_of_deg hp F.s (F.p i t, x)
  have hB := sideC2At_of_deg hb F.s (F.p i t, x)
  have hC := sideC2At_of_deg hc F.s (F.p i t, x)
  have hBi : B i (F.s i (F.p i t).1 (F.p i t).2) x ≠ 0 := by
    rw [F.s_p]
    exact (incident_ne F hx).1
  have hCi : C i (F.s i (F.p i t).1 (F.p i t).2) x ≠ 0 := by
    rw [F.s_p]
    exact (incident_ne F hx).2
  constructor
  · have ha := tendsto_alpha_on_side hi hL hP.continuousAt hB.continuousAt hC.continuousAt
      hBi hCi
    have h := tendsto_dot (ha.comp hargs) hv
    rw [F.s_p, dot_smul_left, F.dot_s_sub, mul_one] at h
    exact h
  · have ha := (tendsto_alpha_derivs_on_side hi hL hP hB hC hBi hCi).1
    have hplain : ContDiffAt ℝ 2 (plain P B i t) x :=
      (regular_plain F hp hb hc i t ht' x hx).1.comp x (f := fun r => (t, r)) (by fun_prop)
    have hd : deriv (fun r => (P i t r / B i t r) • (F.s i).slope) x =
        deriv (plain P B i t) x • (F.s i).slope :=
      ((hplain.differentiableAt (by norm_num)).hasDerivAt.smul_const _).deriv
    have h := tendsto_dot (ha.comp hargs) hv
    rw [F.s_p, hd, dot_smul_left, F.dot_s_sub, mul_one] at h
    refine h.congr' ?_
    have hD := D_ne_zero_on_side F.L F.s B C (F.p i t) x hi hL hBi hCi
    have hs := (smooth_alpha F hp hb hc hD).eventually (by norm_num)
    filter_upwards [hargs.eventually hs] with q hq
    have hslice : ContDiffAt ℝ 2 (alpha F.L F.s P B C (z F i q.1 t)) q.2 :=
      hq.comp q.2 (f := fun r => (z F i q.1 t, r)) (by fun_prop)
    exact (deriv_dot_const (hslice.differentiableAt (by norm_num)) _).symm

/-- The scalar equations on the positive levels approach the polygonal
equations, with uniform local bounds up to both ends of each side. -/
theorem approaches_oval {k p b c : ℕ} (_hk : 3 ≤ k) (F : PolygonData.Frame k)
    {P B C : System k} (hp : ∀ i, Deg k p (P i)) (hb : ∀ i, Deg k b (B i))
    (hc : ∀ i, Deg k c (C i)) :
    Approaches (plain P B) (incident F B C) (oval F P B C) (onOval F B C) := by
  -- The frame already supplies the side identities for every admissible size.
  exact ⟨regular_plain F hp hb hc, oval_bounds F hp hb hc, tendsto_oval_on_side F hp hb hc⟩

end Periodic.PolygonFlow
