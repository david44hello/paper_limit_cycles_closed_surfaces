-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
public import Periodic.Polygon
public import Periodic.PolygonData
@[expose] public section
noncomputable section

/-!
# Radial trajectories of the polygon field

The side parameter increases in the positive angular direction. Evaluating
the normal on the ray determines both the orientation of the field and the
conversion from side parameter to field time. The radial derivative cancels
from the determinant, so this conversion only uses values along the curve.
-/

namespace Periodic.Sections

open Periodic.Polygon Periodic.PolygonData Set

variable {k : ℕ}

/-- The rate of change of field time with respect to the side parameter. -/
def timeFactor (F : Frame k) (i : Fin k) (t r : ℝ) (n : Plane) : ℝ :=
  r * det (F.a i) (F.b i) / (-dot n (F.p i t))

/-- The component of velocity along the ray contributes no signed area. -/
theorem det_radial (F : Frame k) (i : Fin k) (t r r' : ℝ) :
    det (F.p i t) (r' • F.p i t + r • (F.b i - F.a i)) =
      r * det (F.a i) (F.b i) := by
  rw [← F.det_p i t]
  simp only [det, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem timeFactor_pos (F : Frame k) (i : Fin k) {t r : ℝ} {n : Plane}
    (hr : 0 < r) (hn : dot n (F.p i t) < 0) : 0 < timeFactor F i t r n :=
  div_pos (mul_pos hr (F.det_pos i)) (neg_pos.mpr hn)

/-- The clockwise turn of the normal has determinant `-dot n p` with the ray.
The formula uses no choice of a nonzero Cartesian component. -/
theorem eq_smul_clockwise {p n v : Plane} (hv : dot n v = 0) (hn : dot n p < 0) :
    v = (det p v / (-dot n p)) • J true n := by
  have h : (-dot n p) • v = det p v • J true n - dot n v • p := by
    ext <;> simp [dot, det, J] <;> ring
  rw [hv, zero_smul, sub_zero] at h
  rw [div_eq_inv_mul, ← smul_smul, ← h, inv_smul_smul₀ (neg_ne_zero.mpr hn.ne)]

variable {L s : Fin k → Affine} {P B C : Fin k → Scalar}
variable {δ ε t r r' u q : ℝ} {z vz : Plane}

/-- Recover the independent scalar coordinate when evaluating the planar field. -/
theorem normal_on_level (s : Fin k → Affine) (P B C : Fin k → Scalar)
    (hε : 0 < ε) (hH : H L z.1 z.2 = δ + ε * u) :
    normal L s P B C δ ε z = D L s B C z u • gradH L z - ε • omega L s P C z u := by
  have hu : Polygon.u L δ ε z.1 z.2 = u := by
    rw [Polygon.u, hH, add_sub_cancel_left, mul_div_cancel_left₀ _ hε.ne']
  simp only [normal, hu]

/-- Factoring out the common denominator relates tangency to the scalar equation. -/
theorem dot_normal_apply (P : Fin k → Scalar) (ε : ℝ) (v : Plane)
    (hD : 0 < D L s B C z u) :
    dot (D L s B C z u • gradH L z - ε • omega L s P C z u) v =
      D L s B C z u * (dot (gradH L z) v - ε * dot (alpha L s P B C z u) v) := by
  rw [dot_sub_left, dot_smul_left, dot_smul_left, alpha_apply]
  field_simp [hD.ne']

/-- A radial velocity satisfying both differential identities is a positive
multiple of the polynomial field. This holds on the entire supporting line. -/
theorem radial_eq_smul_vectorField (F : Frame k) (i : Fin k)
    (hε : 0 < ε) (hr : 0 < r) (hH : H L z.1 z.2 = δ + ε * u)
    (hD : 0 < D L s B C z u)
    (hvz : vz = r' • F.p i t + r • (F.b i - F.a i))
    (hg : dot (gradH L z) vz = ε * q) (hq : q = dot (alpha L s P B C z u) vz)
    (hn : dot (D L s B C z u • gradH L z - ε • omega L s P C z u) (F.p i t) < 0) :
    0 < timeFactor F i t r (normal L s P B C δ ε z) ∧
      vz = timeFactor F i t r (normal L s P B C δ ε z) •
        vectorField L s P B C δ ε true z := by
  have hlevel := normal_on_level s P B C hε hH
  rw [← hlevel] at hn
  have htangent : dot (normal L s P B C δ ε z) vz = 0 := by
    rw [hlevel, dot_normal_apply P ε vz hD, hg, hq, sub_self, mul_zero]
  refine ⟨timeFactor_pos F i hr hn, ?_⟩
  have hdet : det (F.p i t) vz = r * det (F.a i) (F.b i) := by
    rw [hvz, det_radial]
  unfold timeFactor vectorField
  rw [← hdet]
  exact eq_smul_clockwise htangent hn

/-! ## The derivative along a changing level -/

/-- The change of level feeds back into the evaluation of the one-form. -/
def liftDenom (ε : ℝ) (α w : Plane) : ℝ := 1 - ε * dot α w

/-- Scalar derivative in the side parameter, with partial velocities `v` and `w`
at fixed level and fixed side parameter respectively. -/
def liftSlope (ε : ℝ) (α v w : Plane) : ℝ := dot α v / liftDenom ε α w

/-- Total planar velocity when the level has derivative `ε * q`. -/
def liftVelocity (ε q : ℝ) (v w : Plane) : Plane := v + (ε * q) • w

/-- The derivative with respect to level on the ray through `p`, for gradient `g`. -/
def radialPartial (g p : Plane) : Plane := (dot g p)⁻¹ • p

variable {g α v w p : Plane}

theorem dot_liftVelocity (g : Plane) (ε q : ℝ) (v w : Plane) :
    dot g (liftVelocity ε q v w) = dot g v + ε * q * dot g w := by
  change dotMap g (v + (ε * q) • w) = _
  rw [map_add, map_smul, smul_eq_mul, dotMap_apply, dotMap_apply]

/-- The quotient is the unique scalar derivative compatible with the one-form. -/
theorem liftSlope_iff (hd : liftDenom ε α w ≠ 0) :
    q = liftSlope ε α v w ↔ q = dot α (liftVelocity ε q v w) := by
  rw [liftSlope, eq_div_iff hd, liftDenom, dot_liftVelocity]
  constructor <;> intro h <;> linear_combination h

/-- The partial velocities differentiate the level identity in the two coordinates.
After composition, both identities needed for tangency hold. -/
theorem lift_identities (hv : dot g v = 0) (hw : dot g w = 1)
    (hd : liftDenom ε α w ≠ 0) (hq : q = liftSlope ε α v w)
    (hvz : vz = liftVelocity ε q v w) :
    dot g vz = ε * q ∧ q = dot α vz := by
  rw [hvz]
  exact ⟨by rw [dot_liftVelocity, hv, hw, zero_add, mul_one], (liftSlope_iff hd).mp hq⟩

theorem dot_radialPartial (α g p : Plane) :
    dot α (radialPartial g p) = dot α p / dot g p := by
  change dotMap α ((dot g p)⁻¹ • p) = _
  rw [map_smul, dotMap_apply, smul_eq_mul, div_eq_inv_mul]

theorem dot_radialPartial_self (hp : dot g p ≠ 0) : dot g (radialPartial g p) = 1 := by
  rw [dot_radialPartial, div_self hp]

/-- Varying the level changes only the radial term in the velocity. -/
theorem liftVelocity_radial (g p b : Plane) (ε q r r' : ℝ) :
    liftVelocity ε q (r' • p + r • b) (radialPartial g p) =
      (r' + ε * q / dot g p) • p + r • b := by
  rw [liftVelocity, radialPartial, smul_smul, div_eq_mul_inv, add_smul, add_right_comm]

/-- The radial normal factors into the two denominators and the radial
derivative of the level function. -/
theorem dot_normal_radial (P : Fin k → Scalar) (ε : ℝ)
    (hD : 0 < D L s B C z u) (hp : dot (gradH L z) p ≠ 0) :
    dot (D L s B C z u • gradH L z - ε • omega L s P C z u) p =
      D L s B C z u * dot (gradH L z) p *
        liftDenom ε (alpha L s P B C z u) (radialPartial (gradH L z) p) := by
  rw [dot_normal_apply P ε p hD, liftDenom, dot_radialPartial, mul_assoc (D L s B C z u)]
  congr 1
  field_simp [hp]

theorem dot_normal_radial_neg (hD : 0 < D L s B C z u) (hp : dot (gradH L z) p < 0)
    (hw : w = radialPartial (gradH L z) p)
    (hd : 0 < liftDenom ε (alpha L s P B C z u) w) :
    dot (D L s B C z u • gradH L z - ε • omega L s P C z u) p < 0 := by
  rw [dot_normal_radial P ε hD hp.ne, ← hw]
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hD hp) hd

/-- The fixed-level side velocity and the radial level derivative suffice to
identify the oriented field after the level is allowed to vary. -/
theorem lift_eq_smul_vectorField (F : Frame k) (i : Fin k)
    (hε : 0 < ε) (hr : 0 < r) (hH : H L z.1 z.2 = δ + ε * u)
    (hD : 0 < D L s B C z u)
    (hv : v = r' • F.p i t + r • (F.b i - F.a i)) (hg : dot (gradH L z) v = 0)
    (hp : dot (gradH L z) (F.p i t) < 0) (hw : w = radialPartial (gradH L z) (F.p i t))
    (hd : 0 < liftDenom ε (alpha L s P B C z u) w)
    (hq : q = liftSlope ε (alpha L s P B C z u) v w) (hvz : vz = liftVelocity ε q v w) :
    0 < timeFactor F i t r (normal L s P B C δ ε z) ∧
      vz = timeFactor F i t r (normal L s P B C δ ε z) •
        vectorField L s P B C δ ε true z := by
  have hw' : dot (gradH L z) w = 1 := hw.symm ▸ dot_radialPartial_self hp.ne
  obtain ⟨hgrad, hform⟩ := lift_identities hg hw' hd.ne' hq hvz
  have hvel := liftVelocity_radial (gradH L z) (F.p i t) (F.b i - F.a i) ε q r r'
  rw [← hv, ← hw, ← hvz] at hvel
  exact radial_eq_smul_vectorField F i hε hr hH hD hvel hgrad hform
    (dot_normal_radial_neg hD hp hw hd)

/-! ## Differentiation on a closed side -/

variable {Z : ℝ → Plane} {R U : ℝ → ℝ}

theorem hasDerivAt_radial (F : Frame k) (i : Fin k) (hR : HasDerivAt R r' t) :
    HasDerivAt (fun x => R x • F.p i x) (r' • F.p i t + R t • (F.b i - F.a i)) t := by
  rw [add_comm]
  exact hR.smul (F.hasDerivAt_p i t)

/-- On a radial graph the radius is recovered from the normalized affine equation. -/
theorem radius_eq (F : Frame k) (i : Fin k) (t r : ℝ) :
    r = 1 - F.L i (r • F.p i t).1 (r • F.p i t).2 := by
  have hp := F.L_p i t
  change dot (F.L i).slope (F.p i t) + (F.L i).offset = 0 at hp
  rw [F.offset] at hp
  change r = 1 - (dotMap (F.L i).slope (r • F.p i t) + (F.L i).offset)
  rw [map_smul, smul_eq_mul, dotMap_apply, F.offset,
    show dot (F.L i).slope (F.p i t) = -1 by linarith]
  ring

/-- Recover the radial derivative from the curve itself. The graph identity
is only needed on the closed side, even when differentiating at an endpoint. -/
theorem radial_velocity_of_hasDerivAt (F : Frame k) (i : Fin k)
    (ht : t ∈ Icc (0 : ℝ) 1) (hZ : ∀ x ∈ Icc (0 : ℝ) 1, Z x = R x • F.p i x)
    (hz : HasDerivAt Z vz t) :
    vz = (-dot (F.L i).slope vz) • F.p i t + R t • (F.b i - F.a i) := by
  have hr : HasDerivWithinAt R (-dot (F.L i).slope vz) (Icc 0 1) t := by
    refine (((F.L i).hasDerivAt hz).const_sub 1).hasDerivWithinAt.congr_of_mem ?_ ht
    intro x hx
    rw [hZ x hx]
    exact radius_eq F i x (R x)
  rw [add_comm]
  apply (uniqueDiffOn_Icc_zero_one t ht).eq_deriv _ hz.hasDerivWithinAt
  exact (hr.smul (F.hasDerivAt_p i t).hasDerivWithinAt).congr_of_mem hZ ht

/-- Differentiating the level identity within the side also gives the correct
scalar identity at either endpoint. -/
theorem dot_gradH_of_level (ht : t ∈ Icc (0 : ℝ) 1)
    (hH : ∀ x ∈ Icc (0 : ℝ) 1, H L (Z x).1 (Z x).2 = δ + ε * U x)
    (hz : HasDerivAt Z vz t) (hu : HasDerivAt U q t) :
    dot (gradH L (Z t)) vz = ε * q := by
  apply (uniqueDiffOn_Icc_zero_one t ht).eq_deriv _ (hasDerivAt_H L hz).hasDerivWithinAt
  exact ((hu.const_mul ε).const_add δ).hasDerivWithinAt.congr_of_mem hH ht

/-- The scalar equation on a radial graph gives a positively parametrized
trajectory on the whole closed side. No derivative of the radius is required. -/
theorem hasDerivAt_radial_vectorField (F : Frame k) (i : Fin k)
    (ht : t ∈ Icc (0 : ℝ) 1) (hε : 0 < ε) (hr : 0 < R t)
    (hZ : ∀ x ∈ Icc (0 : ℝ) 1, Z x = R x • F.p i x)
    (hH : ∀ x ∈ Icc (0 : ℝ) 1, H L (Z x).1 (Z x).2 = δ + ε * U x)
    (hD : 0 < D L s B C (Z t) (U t))
    (hz : HasDerivAt Z vz t) (hu : HasDerivAt U q t)
    (hq : q = dot (alpha L s P B C (Z t) (U t)) vz)
    (hn : dot (D L s B C (Z t) (U t) • gradH L (Z t) -
      ε • omega L s P C (Z t) (U t)) (F.p i t) < 0) :
    0 < timeFactor F i t (R t) (normal L s P B C δ ε (Z t)) ∧
      HasDerivAt Z (timeFactor F i t (R t) (normal L s P B C δ ε (Z t)) •
        vectorField L s P B C δ ε true (Z t)) t := by
  obtain ⟨ha, heq⟩ := radial_eq_smul_vectorField F i hε hr (hH t ht) hD
    (radial_velocity_of_hasDerivAt F i ht hZ hz) (dot_gradH_of_level ht hH hz hu) hq hn
  exact ⟨ha, heq ▸ hz⟩

/-! ## Composition with a differentiable level parametrization -/

variable {φ : Plane → Plane} {A : Plane →L[ℝ] Plane}

/-- In the chart `φ (h,t)`, the columns of its derivative are the level and
side velocities. The scalar graph supplies the derivative of the level. -/
theorem hasDerivAt_lift (hφ : HasFDerivAt φ A (δ + ε * U t, t))
    (hv : A (0, 1) = v) (hw : A (1, 0) = w) (hu : HasDerivAt U q t) :
    HasDerivAt (fun x => φ (δ + ε * U x, x)) (liftVelocity ε q v w) t := by
  have hpath := ((hu.const_mul ε).const_add δ).prodMk (hasDerivAt_id' t)
  have hA : A (ε * q, 1) = liftVelocity ε q v w := by
    have hpair : (ε * q, (1 : ℝ)) = (0, 1) + (ε * q) • ((1, 0) : Plane) := by
      ext <;> simp
    rw [hpair, map_add, map_smul, hv, hw, liftVelocity]
  rw [← hA]
  exact hφ.comp_hasDerivAt (f := fun x => (δ + ε * U x, x)) t hpath

/-- A solution of the quotient equation lifts through the level chart to a
trajectory with an explicit positive change of time. -/
theorem hasDerivAt_lift_vectorField (F : Frame k) (i : Fin k)
    (hφ : HasFDerivAt φ A (δ + ε * U t, t)) (hz : φ (δ + ε * U t, t) = z)
    (hε : 0 < ε) (hr : 0 < r) (hH : H L z.1 z.2 = δ + ε * U t)
    (hD : 0 < D L s B C z (U t))
    (hv : A (0, 1) = r' • F.p i t + r • (F.b i - F.a i))
    (hg : dot (gradH L z) (A (0, 1)) = 0)
    (hp : dot (gradH L z) (F.p i t) < 0)
    (hw : A (1, 0) = radialPartial (gradH L z) (F.p i t))
    (hd : 0 < liftDenom ε (alpha L s P B C z (U t)) (A (1, 0)))
    (hu : HasDerivAt U (liftSlope ε (alpha L s P B C z (U t)) (A (0, 1)) (A (1, 0))) t) :
    0 < timeFactor F i t r (normal L s P B C δ ε z) ∧
      HasDerivAt (fun x => φ (δ + ε * U x, x))
        (timeFactor F i t r (normal L s P B C δ ε z) • vectorField L s P B C δ ε true z) t := by
  subst z
  obtain ⟨ha, heq⟩ := lift_eq_smul_vectorField F i hε hr hH hD hv hg hp hw hd rfl rfl
  exact ⟨ha, heq ▸ hasDerivAt_lift hφ rfl rfl hu⟩

/-! ## Continuity of the formulas in their arguments -/

section Continuity

variable {X : Type*} [TopologicalSpace X] {S : Set X}
variable {E Q T ρ : X → ℝ} {G N V W : X → Plane}

theorem continuousOn_dot (hG : ContinuousOn G S) (hV : ContinuousOn V S) :
    ContinuousOn (fun x => dot (G x) (V x)) S :=
  (hG.fst.mul hV.fst).add (hG.snd.mul hV.snd)

theorem continuousOn_radialPartial (hG : ContinuousOn G S) (hV : ContinuousOn V S)
    (hp : ∀ x ∈ S, dot (G x) (V x) ≠ 0) :
    ContinuousOn (fun x => radialPartial (G x) (V x)) S :=
  ((continuousOn_dot hG hV).inv₀ hp).smul hV

theorem continuousOn_liftDenom (hE : ContinuousOn E S) (hG : ContinuousOn G S)
    (hW : ContinuousOn W S) :
    ContinuousOn (fun x => liftDenom (E x) (G x) (W x)) S :=
  continuousOn_const.sub (hE.mul (continuousOn_dot hG hW))

theorem continuousOn_liftSlope (hE : ContinuousOn E S) (hG : ContinuousOn G S)
    (hV : ContinuousOn V S) (hW : ContinuousOn W S)
    (hd : ∀ x ∈ S, liftDenom (E x) (G x) (W x) ≠ 0) :
    ContinuousOn (fun x => liftSlope (E x) (G x) (V x) (W x)) S :=
  (continuousOn_dot hG hV).div (continuousOn_liftDenom hE hG hW) hd

theorem continuousOn_liftVelocity (hE : ContinuousOn E S) (hQ : ContinuousOn Q S)
    (hV : ContinuousOn V S) (hW : ContinuousOn W S) :
    ContinuousOn (fun x => liftVelocity (E x) (Q x) (V x) (W x)) S :=
  hV.add ((hE.mul hQ).smul hW)

/-- Continuity of the change of time only requires transversality and
continuity of the parameter, the radius and the normal. -/
theorem continuousOn_timeFactor (F : Frame k) (i : Fin k) (hT : ContinuousOn T S)
    (hr : ContinuousOn ρ S) (hn : ContinuousOn N S)
    (hp : ∀ x ∈ S, dot (N x) (F.p i (T x)) ≠ 0) :
    ContinuousOn (fun x => timeFactor F i (T x) (ρ x) (N x)) S := by
  have hc : Continuous (F.p i) :=
    continuous_iff_continuousAt.mpr fun x => (F.hasDerivAt_p i x).continuousAt
  exact (hr.mul continuousOn_const).div
    (continuousOn_dot hn (hc.comp_continuousOn hT)).neg fun x hx => neg_ne_zero.mpr (hp x hx)

end Continuity

end Periodic.Sections
