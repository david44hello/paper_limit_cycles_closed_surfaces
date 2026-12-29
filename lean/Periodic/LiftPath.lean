-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
public import Periodic.PolygonFlow
@[expose] public section
noncomputable section

open Set

namespace Periodic.PolygonFlow
open Periodic.Polygon PolygonData Rays Oval Sections

variable {k : ℕ}

/-- The fixed-level velocity is tangent to the oval. Uniqueness of the derivative
within the closed side also gives tangency at the two vertices. -/
private theorem fixed_level_tangent (F : Frame k) (i : Fin k) {h t : ℝ} {v : Plane}
    (hh : h ∈ Ioo 0 (rayWidth k ^ k)) (ht : t ∈ Icc (0 : ℝ) 1)
    (hv : HasDerivAt (z F i h) v t) :
    dot (gradH F.L (z F i h t)) v = 0 := by
  apply (uniqueDiffOn_Icc_zero_one t ht).eq_deriv _ (hasDerivAt_H F.L hv).hasDerivWithinAt
  exact (hasDerivAt_const t h).hasDerivWithinAt.congr_of_mem (fun _ hx => H_z F i hh hx) ht

/-- Along a continuous choice of levels, the side radii vary continuously. -/
private theorem continuousOn_side_radius (F : Frame k) (i : Fin k) {h : ℝ → ℝ}
    (hc : ContinuousOn h (Icc 0 1))
    (hh : ∀ t ∈ Icc (0 : ℝ) 1, h t ∈ Ioo 0 (rayWidth k ^ k)) :
    ContinuousOn (fun t => radius F.L (h t) (F.p i t)) (Icc 0 1) := by
  have hp : ContinuousOn (F.p i) (Icc 0 1) :=
    fun t _ => (F.hasDerivAt_p i t).continuousAt.continuousWithinAt
  have hm : MapsTo (fun t => (h t, F.p i t)) (Icc 0 1)
      (Icc 0 (rayWidth k ^ k) ×ˢ {x | Corner.OnBoundary F.L x}) :=
    fun t ht => ⟨Ioo_subset_Icc_self (hh t ht), onBoundary_p F i ht⟩
  have hr := (continuousOn_radius F.offset).comp (hc.prodMk hp) hm
  exact hr

/-- A solution of the lifted scalar equation traces the clockwise polynomial
field on a closed side, with a continuous positive change of time. The normal
is strictly inward along each parametrizing ray. -/
theorem lift_path {k p b c : ℕ} (hk : 3 ≤ k) (F : PolygonData.Frame k)
    {P B C : System k} (hp : ∀ i, Deg k p (P i)) (hb : ∀ i, Deg k b (B i))
    (hc : ∀ i, Deg k c (C i)) {δ ε : ℝ} (hε : 0 < ε) (i : Fin k) {u : ℝ → ℝ}
    (hu : Solves (lifted F P B C δ ε i) 0 1 u)
    (huv : ∀ t ∈ Icc (0 : ℝ) 1, onLift F P B C δ ε i t (u t)) :
    let γ := fun t => Oval.z F i (δ + ε * u t) t
    (∀ t ∈ Icc (0 : ℝ) 1, Polygon.dot (Polygon.normal F.L F.s P B C δ ε (γ t))
      (F.p i t) < 0) ∧
    ∃ a : ℝ → ℝ, ContinuousOn a (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1, 0 < a t ∧
      HasDerivAt γ (a t • Polygon.vectorField F.L F.s P B C δ ε true (γ t)) t := by
  intro γ
  let h := fun t => δ + ε * u t
  let r := fun t => radius F.L (h t) (F.p i t)
  let N := fun t => normal F.L F.s P B C δ ε (γ t)
  have hh : ∀ t ∈ Icc (0 : ℝ) 1, h t ∈ Ioo 0 (rayWidth k ^ k) :=
    fun t ht => (huv t ht).1.1
  have hH : ∀ t ∈ Icc (0 : ℝ) 1, H F.L (γ t).1 (γ t).2 = δ + ε * u t :=
    fun t ht => H_z F i (hh t ht) ht
  have hw : ∀ t ∈ Icc (0 : ℝ) 1, zd F i (h t) t =
      radialPartial (gradH F.L (γ t)) (F.p i t) :=
    fun t ht => deriv_z_h F i (hh t ht) ht
  -- The positive lift denominator preserves radial transversality.
  have hn : ∀ t ∈ Icc (0 : ℝ) 1, dot (N t) (F.p i t) < 0 := by
    intro t ht
    unfold N
    rw [normal_on_level F.s P B C hε (hH t ht)]
    exact dot_normal_radial_neg (huv t ht).1.2 (dot_gradH_z_neg F i (hh t ht) ht)
      (hw t ht) (huv t ht).2
  refine ⟨hn, fun t => timeFactor F i t (r t) (N t), ?_, ?_⟩
  · have hu' : ContinuousOn u (Icc 0 1) := fun t ht => (hu t ht).continuousAt.continuousWithinAt
    have hcont : ContinuousOn h (Icc 0 1) := continuousOn_const.add (continuousOn_const.mul hu')
    have hp' : ContinuousOn (F.p i) (Icc 0 1) :=
      fun t _ => (F.hasDerivAt_p i t).continuousAt.continuousWithinAt
    have hr : ContinuousOn r (Icc 0 1) := continuousOn_side_radius F i hcont hh
    have hγ : ContinuousOn γ (Icc 0 1) := hr.smul hp'
    have hdeg := fieldDeg_normal F.L F.s δ ε hp hb hc
    have hnormal : Continuous (normal F.L F.s P B C δ ε) :=
      (Corner.contDiff_of_deg hdeg.1 0).continuous.prodMk
        (Corner.contDiff_of_deg hdeg.2 0).continuous
    exact continuousOn_timeFactor F i (T := id) (N := N) continuousOn_id hr
      (hnormal.comp_continuousOn hγ) fun t ht => (hn t ht).ne
  · intro t ht
    -- Restrict the chart differential to the side and level coordinate lines.
    let φ := fun q : Plane => z F i q.1 q.2
    let A := fderiv ℝ φ (h t, t)
    have hφ : HasFDerivAt φ A (δ + ε * u t, t) :=
      (analyticAt_z F i (hh t ht) ht).differentiableAt.hasFDerivAt
    have hv : HasDerivAt (z F i (h t)) (A (0, 1)) t :=
      hφ.comp_hasDerivAt (f := fun x => (h t, x)) t
        ((hasDerivAt_const t (h t)).prodMk (hasDerivAt_id' t))
    have hlevel : zd F i (h t) t = A (1, 0) :=
      (hφ.comp_hasDerivAt (f := fun x => (x, t)) (h t)
        ((hasDerivAt_id' (h t)).prodMk (hasDerivAt_const (h t) t))).deriv
    -- With at least three sides the radial interval has width at most one eighth.
    have hwidth : rayWidth k ≤ 1 / 8 := by
      have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
      rw [rayWidth, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hr : 0 < r t :=
      lt_trans (sub_pos.mpr (lt_of_le_of_lt hwidth (by norm_num)))
        (radius_mem F.offset (onBoundary_p F i ht) (hh t ht)).1
    have hrad := radial_velocity_of_hasDerivAt F i (Z := z F i (h t))
      (R := fun x => radius F.L (h t) (F.p i x)) ht (fun _ _ => rfl) hv
    refine Sections.hasDerivAt_lift_vectorField F i (U := u) (δ := δ) (ε := ε) (z := γ t)
      (φ := φ) (A := A) (L := F.L) (t := t) (r := r t)
      (P := P) (B := B) (C := C) (s := F.s) hφ rfl hε hr (hH t ht) (huv t ht).1.2
      hrad (fixed_level_tangent F i (hh t ht) ht hv) (dot_gradH_z_neg F i (hh t ht) ht)
      (hlevel.symm.trans (hw t ht)) ?_ ?_
    · rw [← hlevel]
      exact (huv t ht).2
    · rw [← hv.deriv, ← hlevel]
      exact hu t ht

end Periodic.PolygonFlow
