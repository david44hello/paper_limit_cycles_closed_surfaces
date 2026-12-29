-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
public import Periodic.PolygonData
public import Periodic.Rays
@[expose] public section
noncomputable section

/-!
# The transversal through the initial vertex direction

The inward equations determine the scale of a boundary point on any
positive ray. Thus the first vertex direction occurs only at the two
ends of a traversal. On this ray the level of the product of the side
equations gives a local parameter for the section.
-/

namespace Periodic.SectionRay

open Periodic.Polygon PolygonData Corner Rays Set Filter Topology

variable {k : ℕ} (F : Frame k) (hk : 3 ≤ k)

/-- The outgoing side at the initial vertex. -/
def first : Fin k := ⟨0, by omega⟩

/-- The incoming side at the initial vertex. -/
def last : Fin k := ⟨k - 1, by omega⟩

@[simp] theorem nextIndex_last : nextIndex (last hk) = first hk := by
  apply Fin.ext
  change (k - 1 + 1) % k = 0
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k), Nat.mod_self]

theorem onBoundary_p (i : Fin k) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    OnBoundary F.L (F.p i t) :=
  ⟨fun j => F.L_p_nonneg i j ht, i, F.L_p i t⟩

theorem onBoundary_first : OnBoundary F.L (F.a (first hk)) :=
  ⟨F.L_a_nonneg (first hk), first hk, F.L_a (first hk)⟩

variable {L : Fin k → Affine} {z w : Plane} {r s t : ℝ} {i : Fin k}

/-- An incident equation at the first boundary point bounds its scale
by that of any coincident nonnegative multiple of a boundary point. -/
private theorem scale_le_of_smul_eq (hL : ∀ j, (L j).offset = 1)
    (hz : OnBoundary L z) (hw : OnBoundary L w) (hs : 0 ≤ s)
    (he : r • z = s • w) : r ≤ s := by
  obtain ⟨j, hj⟩ := hz.2
  have h : 1 - s ≤ 1 - r := calc
    1 - s ≤ L j (s • w).1 (s • w).2 := affine_on_ray_ge hL hw hs j
    _ = L j (r • z).1 (r • z).2 := by rw [he]
    _ = 1 - r := by
      rw [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul, affine_on_ray hL, hj]
      simp
  exact (sub_le_sub_iff_left 1).mp h

/-- Coincident positive multiples have the same radius and boundary point. -/
theorem eq_of_smul_eq_smul_onBoundary (hL : ∀ j, (L j).offset = 1)
    (hz : OnBoundary L z) (hw : OnBoundary L w) (hr : 0 < r) (hs : 0 < s)
    (he : r • z = s • w) : r = s ∧ z = w := by
  have hrs := le_antisymm (scale_le_of_smul_eq hL hz hw hs.le he)
    (scale_le_of_smul_eq hL hw hz hr.le he.symm)
  subst s
  refine ⟨rfl, ?_⟩
  simpa only [inv_smul_smul₀ hr.ne'] using congrArg (fun v : Plane => r⁻¹ • v) he

/-- The only two side parameters of the initial vertex. -/
theorem p_eq_first_iff (ht : t ∈ Icc (0 : ℝ) 1) :
    F.p i t = F.a (first hk) ↔ (i = first hk ∧ t = 0) ∨ (i = last hk ∧ t = 1) := by
  constructor
  · intro hp
    have hz : F.L (first hk) (F.p i t).1 (F.p i t).2 = 0 := by rw [hp, F.L_a]
    rcases (F.L_p_eq_zero_iff i (first hk) ht).mp hz with hi | ⟨ht₀, _⟩ | ⟨ht₁, hi⟩
    · subst i
      exact Or.inl ⟨rfl, by rw [← F.s_p (first hk) t, hp, F.s_a]⟩
    · rw [ht₀, F.p_zero] at hp
      exact Or.inl ⟨F.a_injective hp, ht₀⟩
    · exact Or.inr ⟨nextIndex_injective (hi.symm.trans (nextIndex_last hk).symm), ht₁⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact F.p_zero _
    · rw [F.p_one, F.b_next, nextIndex_last]

/-- A hit on the positive ray identifies the radius, the boundary point
and the end of the traversal at which the hit occurs. -/
theorem smul_p_eq_smul_first (ht : t ∈ Icc (0 : ℝ) 1) (hr : 0 < r) (hs : 0 < s)
    (he : r • F.p i t = s • F.a (first hk)) :
    r = s ∧ F.p i t = F.a (first hk) ∧
      ((i = first hk ∧ t = 0) ∨ (i = last hk ∧ t = 1)) := by
  obtain ⟨hrs, hp⟩ := eq_of_smul_eq_smul_onBoundary F.offset
    (onBoundary_p F i ht) (onBoundary_first F hk) hr hs he
  exact ⟨hrs, hp, (p_eq_first_iff F hk ht).mp hp⟩

theorem on_first_ray_iff (ht : t ∈ Icc (0 : ℝ) 1) (hr : 0 < r) :
    (∃ s : ℝ, 0 < s ∧ r • F.p i t = s • F.a (first hk)) ↔
      (i = first hk ∧ t = 0) ∨ (i = last hk ∧ t = 1) := by
  constructor
  · rintro ⟨s, hs, he⟩
    exact (smul_p_eq_smul_first F hk ht hr hs he).2.2
  · intro hend
    exact ⟨r, hr, by rw [(p_eq_first_iff F hk ht).mpr hend]⟩

/-! ## The scalar coordinate on the ray -/

variable {δ ε x y h : ℝ}

/-- On any parametrized level the scalar coordinate inverts the change of level. -/
theorem u_of_H_eq (hε : ε ≠ 0) (hH : H L z.1 z.2 = δ + ε * x) :
    u L δ ε z.1 z.2 = x := by
  rw [u, hH, add_sub_cancel_left, mul_div_cancel_left₀ _ hε]

/-- Intersection of the level with the ray through the initial vertex. -/
def levelPoint (h : ℝ) : Plane :=
  radius F.L h (F.a (first hk)) • F.a (first hk)

/-- The section parametrized by the scalar initial value. -/
def sectionMap (δ ε x : ℝ) : Plane :=
  levelPoint F hk (δ + ε * x)

theorem H_levelPoint (hh : h ∈ Ioo 0 (rayWidth k ^ k)) :
    H F.L (levelPoint F hk h).1 (levelPoint F hk h).2 = h :=
  radialH_radius F.offset (onBoundary_first F hk) hh

/-- Testing the normal against the section point or against the vertex
gives the same sign. -/
theorem dot_levelPoint_neg_iff (n : Plane) (hh : h ∈ Ioo 0 (rayWidth k ^ k)) :
    dot n (levelPoint F hk h) < 0 ↔ dot n (F.a (first hk)) < 0 := by
  have hr := pos_of_mem_ray
    (Ioo_subset_Ico_self (radius_mem F.offset (onBoundary_first F hk) hh))
  rw [levelPoint, dot_smul_right, mul_neg_iff]
  simp [hr, hr.not_gt]

theorem u_sectionMap (hε : ε ≠ 0) (hx : δ + ε * x ∈ Ioo 0 (rayWidth k ^ k)) :
    u F.L δ ε (sectionMap F hk δ ε x).1 (sectionMap F hk δ ε x).2 = x :=
  u_of_H_eq hε (H_levelPoint F hk hx)

theorem sectionMap_injOn (δ : ℝ) (hε : ε ≠ 0) :
    InjOn (sectionMap F hk δ ε) {x | δ + ε * x ∈ Ioo 0 (rayWidth k ^ k)} := by
  intro x hx y hy he
  have hu := u_sectionMap F hk hε (δ := δ) (x := x) hx
  rw [he, u_sectionMap F hk hε hy] at hu
  exact hu.symm

/-- A lifted side meets the section exactly at the two ends of the turn,
and the point of intersection recovers the scalar value on that side. -/
theorem side_eq_sectionMap_iff (ht : t ∈ Icc (0 : ℝ) 1) (hε : ε ≠ 0)
    (hx : δ + ε * x ∈ Ioo 0 (rayWidth k ^ k)) (hy : δ + ε * y ∈ Ioo 0 (rayWidth k ^ k)) :
    radius F.L (δ + ε * x) (F.p i t) • F.p i t = sectionMap F hk δ ε y ↔
      x = y ∧ ((i = first hk ∧ t = 0) ∨ (i = last hk ∧ t = 1)) := by
  constructor
  · intro he
    have hp := onBoundary_p F i ht
    have hr := pos_of_mem_ray (Ioo_subset_Ico_self (radius_mem F.offset hp hx))
    have hs := pos_of_mem_ray
      (Ioo_subset_Ico_self (radius_mem F.offset (onBoundary_first F hk) hy))
    have hu : u F.L δ ε (radius F.L (δ + ε * x) (F.p i t) • F.p i t).1
        (radius F.L (δ + ε * x) (F.p i t) • F.p i t).2 = x :=
      u_of_H_eq hε (radialH_radius F.offset hp hx)
    rw [he, u_sectionMap F hk hε hy] at hu
    exact ⟨hu.symm, (smul_p_eq_smul_first F hk ht hr hs he).2.2⟩
  · rintro ⟨rfl, hend⟩
    rw [(p_eq_first_iff F hk ht).mpr hend]
    rfl

/-! ## Regularity in the level and in the scalar coordinate -/

/-- Near an interior level the selected radius is the smooth local inverse
of the radial product. The open bounds keep the inverse on the chosen branch. -/
theorem contDiffAt_radius (hL : ∀ j, (L j).offset = 1) (hz : OnBoundary L z)
    (hh : h ∈ Ioo 0 (rayWidth k ^ k)) :
    ContDiffAt ℝ 2 (fun v => radius L v z) h := by
  let ρ := radius L h z
  have hρ : ρ ∈ Ioo (1 - rayWidth k) 1 := radius_mem hL hz hh
  have he : radialH L z ρ = h := radialH_radius hL hz hh
  have hc : ContDiffAt ℝ 2 (radialH L z) ρ := by
    have hline : ContDiff ℝ 2 (fun r : ℝ => r • z) := contDiff_id.smul contDiff_const
    exact ((contDiff_of_deg (deg_H L) 2).comp hline).contDiffAt
  have hd := (hasDerivAt_radialH L z ρ).hasFDerivAt_equiv (dot_gradH_radius_neg hL hz hh).ne
  have hn : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  have hleft : ∀ᶠ r in 𝓝 ρ, radius L (radialH L z r) z = r := by
    filter_upwards [Ioo_mem_nhds hρ.1 hρ.2] with r hr
    exact radius_eq_of_eq hL hz (Ioo_subset_Icc_self hr) rfl
  have hlocal := (hc.hasStrictFDerivAt hd hn).localInverse_unique
    (g := fun v => radius L v z) hleft
  rw [← he]
  exact (hc.to_localInverse hd hn).congr_of_eventuallyEq hlocal

/-- The level derivative of the radius is the reciprocal radial derivative. -/
theorem hasDerivAt_radius (hL : ∀ j, (L j).offset = 1) (hz : OnBoundary L z)
    (hh : h ∈ Ioo 0 (rayWidth k ^ k)) :
    HasDerivAt (fun v => radius L v z) (dot (gradH L (radius L h z • z)) z)⁻¹ h := by
  apply HasDerivAt.of_local_left_inverse (contDiffAt_radius hL hz hh).continuousAt
    (hasDerivAt_radialH L z _) (dot_gradH_radius_neg hL hz hh).ne
  filter_upwards [Ioo_mem_nhds hh.1 hh.2] with v hv
  exact radialH_radius hL hz hv

theorem contDiffAt_levelPoint (hh : h ∈ Ioo 0 (rayWidth k ^ k)) :
    ContDiffAt ℝ 2 (levelPoint F hk) h :=
  (contDiffAt_radius F.offset (onBoundary_first F hk) hh).smul contDiffAt_const

theorem hasDerivAt_levelPoint (hh : h ∈ Ioo 0 (rayWidth k ^ k)) :
    HasDerivAt (levelPoint F hk)
      ((dot (gradH F.L (levelPoint F hk h)) (F.a (first hk)))⁻¹ • F.a (first hk)) h :=
  (hasDerivAt_radius F.offset (onBoundary_first F hk) hh).smul_const _

theorem dot_gradH_deriv_levelPoint (hh : h ∈ Ioo 0 (rayWidth k ^ k)) :
    dot (gradH F.L (levelPoint F hk h)) (deriv (levelPoint F hk) h) = 1 := by
  rw [(hasDerivAt_levelPoint F hk hh).deriv, dot_smul_right]
  exact inv_mul_cancel₀ (dot_gradH_radius_neg F.offset (onBoundary_first F hk) hh).ne

theorem contDiffAt_sectionMap (hx : δ + ε * x ∈ Ioo 0 (rayWidth k ^ k)) :
    ContDiffAt ℝ 2 (sectionMap F hk δ ε) x :=
  (contDiffAt_levelPoint F hk hx).comp x
    (show ContDiffAt ℝ 2 (fun y => δ + ε * y) x from
      contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id))

theorem hasDerivAt_sectionMap (hx : δ + ε * x ∈ Ioo 0 (rayWidth k ^ k)) :
    HasDerivAt (sectionMap F hk δ ε)
      ((ε / dot (gradH F.L (sectionMap F hk δ ε x)) (F.a (first hk))) • F.a (first hk)) x := by
  have hlin : HasDerivAt (fun y => δ + ε * y) ε x := by
    simpa using ((hasDerivAt_id' x).const_mul ε).const_add δ
  rw [div_eq_mul_inv, ← smul_smul]
  exact (hasDerivAt_levelPoint F hk hx).scomp x hlin

/-- Along the section the differential of the level is exactly the scale
of the scalar coordinate, positive when the scale is positive. -/
theorem dot_gradH_deriv_sectionMap (hx : δ + ε * x ∈ Ioo 0 (rayWidth k ^ k)) :
    dot (gradH F.L (sectionMap F hk δ ε x)) (deriv (sectionMap F hk δ ε) x) = ε := by
  rw [(hasDerivAt_sectionMap F hk hx).deriv, dot_smul_right]
  exact div_mul_cancel₀ _ (dot_gradH_radius_neg F.offset (onBoundary_first F hk) hx).ne

/-! ## Transversality to the rotated normal -/

/-- A radial tangent on which the level differential is positive cannot
be parallel to a quarter-turn of a normal with negative radial component. -/
theorem det_J_ne_zero_of_radial (clockwise : Bool) {a v g n : Plane} (hv : v = r • a)
    (hlevel : 0 < dot g v) (hn : dot n a < 0) :
    det v (J clockwise n) ≠ 0 := by
  have hr : r ≠ 0 := by
    rw [hv, dot_smul_right] at hlevel
    exact left_ne_zero_of_mul hlevel.ne'
  have hnv : dot n v ≠ 0 := by
    rw [hv, dot_smul_right]
    exact mul_ne_zero hr hn.ne
  intro he
  apply hnv
  cases clockwise <;> simp [det, J, dot] at he ⊢ <;> linarith

variable (P B C : Fin k → Scalar) (clockwise : Bool)

/-- The transversal parametrized directly by the level of the product. -/
theorem transverse_levelPoint (hh : h ∈ Ioo 0 (rayWidth k ^ k))
    (hn : dot (normal F.L F.s P B C δ ε (levelPoint F hk h)) (F.a (first hk)) < 0) :
    Transverse (vectorField F.L F.s P B C δ ε clockwise) (levelPoint F hk) h := by
  have hlevel : 0 < dot (gradH F.L (levelPoint F hk h)) (deriv (levelPoint F hk) h) := by
    rw [dot_gradH_deriv_levelPoint F hk hh]
    exact zero_lt_one
  exact ⟨contDiffAt_levelPoint F hk hh,
    det_J_ne_zero_of_radial clockwise (hasDerivAt_levelPoint F hk hh).deriv hlevel hn⟩

/-- The two choices of angular orientation both give a nonzero determinant
at the scalar section. -/
theorem det_sectionMap_ne_zero (hε : 0 < ε) (hx : δ + ε * x ∈ Ioo 0 (rayWidth k ^ k))
    (hn : dot (normal F.L F.s P B C δ ε (sectionMap F hk δ ε x)) (F.a (first hk)) < 0) :
    det (deriv (sectionMap F hk δ ε) x)
      (vectorField F.L F.s P B C δ ε clockwise (sectionMap F hk δ ε x)) ≠ 0 := by
  have hlevel : 0 < dot (gradH F.L (sectionMap F hk δ ε x)) (deriv (sectionMap F hk δ ε) x) :=
    hε.trans_eq (dot_gradH_deriv_sectionMap F hk hx).symm
  exact det_J_ne_zero_of_radial clockwise (hasDerivAt_sectionMap F hk hx).deriv hlevel hn

/-- The scalar initial value parametrizes a twice continuously differentiable
transversal wherever the normal has negative radial component. -/
theorem transverse_sectionMap (hε : 0 < ε) (hx : δ + ε * x ∈ Ioo 0 (rayWidth k ^ k))
    (hn : dot (normal F.L F.s P B C δ ε (sectionMap F hk δ ε x)) (F.a (first hk)) < 0) :
    Transverse (vectorField F.L F.s P B C δ ε clockwise) (sectionMap F hk δ ε) x :=
  ⟨contDiffAt_sectionMap F hk hx, det_sectionMap_ne_zero F hk P B C clockwise hε hx hn⟩

end Periodic.SectionRay
