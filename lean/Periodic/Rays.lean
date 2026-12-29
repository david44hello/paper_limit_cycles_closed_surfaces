-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
public import Periodic.Polygon
public import Periodic.Corner
@[expose] public section
noncomputable section

/-!
# Level sets on rays to the polygon boundary

For a boundary point `z`, use the parameter `r` on the segment from the origin
to `z`. An incident affine factor equals `1 - r` on this segment. Its omitted
product controls the radial derivative even when several sides meet at `z`.
-/

open Set Filter Topology
namespace Periodic.Rays
open Periodic.Polygon Periodic.Corner

variable {k : ℕ} {L : Fin k → Affine} {z : Plane} {r δ : ℝ}

/-- Width in the radial parameter of the interval used for every ray. -/
def rayWidth (k : ℕ) : ℝ := 1 / (2 * (k : ℝ) + 2)

theorem rayWidth_pos (k : ℕ) : 0 < rayWidth k := by
  unfold rayWidth
  positivity

theorem rayWidth_lt_one (k : ℕ) : rayWidth k < 1 := by
  unfold rayWidth
  rw [div_lt_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) k]

private theorem mul_rayWidth_le (k : ℕ) : (k : ℝ) * rayWidth k ≤ 1 / 2 := by
  unfold rayWidth
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith

/-- The product along a ray, with the boundary point at parameter one. -/
def radialH (L : Fin k → Affine) (z : Plane) (r : ℝ) : ℝ :=
  H L (r * z.1) (r * z.2)

theorem hasDerivAt_radialH (L : Fin k → Affine) (z : Plane) (r : ℝ) :
    HasDerivAt (radialH L z) (dot (gradH L (r • z)) z) r := by
  have h : HasDerivAt (fun t : ℝ => t • z) z r := by
    simpa using (hasDerivAt_id' r).smul_const z
  exact hasDerivAt_H L h

theorem continuous_radialH (L : Fin k → Affine) (z : Plane) :
    Continuous (radialH L z) :=
  continuous_iff_continuousAt.mpr fun r => (hasDerivAt_radialH L z r).continuousAt

theorem continuous_radialH_uncurry (L : Fin k → Affine) :
    Continuous (fun p : Plane × ℝ => radialH L p.1 p.2) := by
  have hH : Continuous (fun x : Plane => H L x.1 x.2) :=
    continuous_iff_continuousAt.mpr fun x => (hasFDerivAt_H L x).continuousAt
  exact hH.comp (continuous_snd.smul continuous_fst)

theorem dot_smul_right (a z : Plane) (r : ℝ) : dot a (r • z) = r * dot a z :=
  (dotMap a).map_smul r z

/-- Differentiate along a moving ray, separating the boundary velocity
from the change of the radial parameter. -/
theorem hasDerivAt_radialH_comp (L : Fin k → Affine) {γ : ℝ → Plane} {ρ : ℝ → ℝ}
    {t ρ' : ℝ} {v : Plane} (hγ : HasDerivAt γ v t) (hρ : HasDerivAt ρ ρ' t) :
    HasDerivAt (fun s => radialH L (γ s) (ρ s))
      (ρ t * dot (gradH L (ρ t • γ t)) v + ρ' * dot (gradH L (ρ t • γ t)) (γ t)) t := by
  have h := hasDerivAt_H L (hρ.smul hγ)
  have hadd (a x y : Plane) : dot a (x + y) = dot a x + dot a y :=
    (dotMap a).map_add x y
  rw [hadd, dot_smul_right, dot_smul_right] at h
  exact h

theorem affine_on_ray (hL : ∀ i, (L i).offset = 1) (z : Plane) (r : ℝ) (i : Fin k) :
    L i (r * z.1) (r * z.2) = 1 - r + r * L i z.1 z.2 := by
  change dot (L i).slope (r • z) + (L i).offset =
    1 - r + r * (dot (L i).slope z + (L i).offset)
  rw [dot_smul_right, hL i]
  ring

theorem affine_on_ray_ge (hL : ∀ i, (L i).offset = 1) (hz : OnBoundary L z)
    (hr : 0 ≤ r) (i : Fin k) : 1 - r ≤ L i (r * z.1) (r * z.2) := by
  rw [affine_on_ray hL]
  exact le_add_of_nonneg_right (mul_nonneg hr (hz.1 i))

theorem ray_inside (hL : ∀ i, (L i).offset = 1) (hz : OnBoundary L z)
    (hr : r ∈ Ico (0 : ℝ) 1) : r • z ∈ inside L :=
  fun i => (sub_pos.mpr hr.2).trans_le (affine_on_ray_ge hL hz hr.1 i)

theorem radialH_one (hz : OnBoundary L z) : radialH L z 1 = 0 := by
  obtain ⟨i, hi⟩ := hz.2
  rw [radialH, one_mul, one_mul, H_eq_mul_W L i, hi, zero_mul]

/-- A lower bound independent of the boundary point and its incident sides. -/
theorem pow_le_radialH (hL : ∀ i, (L i).offset = 1) (hz : OnBoundary L z)
    (hr : r ∈ Icc (0 : ℝ) 1) : (1 - r) ^ k ≤ radialH L z r := by
  calc
    _ = ∏ _i : Fin k, (1 - r) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => sub_nonneg.mpr hr.2)
      (fun i _ => affine_on_ray_ge hL hz hr.1 i)

/-- The differential is a sum of the side differentials with omitted products
as coefficients. -/
theorem dot_gradH_eq_sum (L : Fin k → Affine) (x v : Plane) :
    dot (gradH L x) v = ∑ i, W L i x.1 x.2 * dot (L i).slope v := by
  simp only [dot, gradH, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, Finset.sum_mul, ← Finset.sum_add_distrib, mul_add, mul_assoc]

theorem dot_gradH_self (hL : ∀ i, (L i).offset = 1) (x : Plane) :
    dot (gradH L x) x = k * H L x.1 x.2 - weightSum L x := by
  rw [dot_gradH_eq_sum]
  calc
    _ = ∑ i, (H L x.1 x.2 - W L i x.1 x.2) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [H_eq_mul_W L i]
      change _ = (dot (L i).slope x + (L i).offset) * _ - _
      rw [hL]
      ring
    _ = _ := by simp [Finset.sum_sub_distrib, weightSum]

/-- An incident side contributes exactly the product divided by the radial gap. -/
theorem radialH_div_le_weightSum (hL : ∀ i, (L i).offset = 1) (hz : OnBoundary L z)
    (hr : r ∈ Ico (0 : ℝ) 1) :
    radialH L z r / (1 - r) ≤ weightSum L (r • z) := by
  obtain ⟨i, hi⟩ := hz.2
  have hW : W L i (r • z).1 (r • z).2 ≤ weightSum L (r • z) :=
    Finset.single_le_sum (fun j _ => (W_pos (ray_inside hL hz hr) j).le)
      (Finset.mem_univ i)
  rw [radialH, H_eq_mul_W L i, affine_on_ray hL, hi, mul_zero, add_zero,
    mul_div_cancel_left₀ _ (sub_pos.mpr hr.2).ne']
  exact hW

theorem pos_of_mem_ray (hr : r ∈ Ico (1 - rayWidth k) 1) : 0 < r :=
  (sub_pos.mpr (rayWidth_lt_one k)).trans_le hr.1

/-- The radial differential dominates half the total weight in magnitude.
The bound holds up to the inner endpoint and needs no regularity of the boundary. -/
theorem dot_gradH_ray_le (hL : ∀ i, (L i).offset = 1) (hz : OnBoundary L z)
    (hr : r ∈ Ico (1 - rayWidth k) 1) :
    dot (gradH L (r • z)) z ≤ -(1 / 2) * weightSum L (r • z) := by
  have hr0 := pos_of_mem_ray hr
  have hr' : r ∈ Ico (0 : ℝ) 1 := ⟨hr0.le, hr.2⟩
  let : Nonempty (Fin k) := ⟨hz.2.choose⟩
  have hS := (weightSum_pos (ray_inside hL hz hr')).le
  have hH := (div_le_iff₀ (sub_pos.mpr hr.2)).mp (radialH_div_le_weightSum hL hz hr')
  have hk : (k : ℝ) * (1 - r) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (show 1 - r ≤ rayWidth k by linarith [hr.1])
      (Nat.cast_nonneg k)).trans (mul_rayWidth_le k)
  apply le_of_mul_le_mul_left _ hr0
  rw [← dot_smul_right, dot_gradH_self hL]
  change k * radialH L z r - weightSum L (r • z) ≤ _
  linarith only [mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg (α := ℝ) k),
    mul_le_mul_of_nonneg_right hk hS, mul_le_of_le_one_left hS hr.2.le]

theorem dot_gradH_ray_neg (hL : ∀ i, (L i).offset = 1) (hz : OnBoundary L z)
    (hr : r ∈ Ico (1 - rayWidth k) 1) : dot (gradH L (r • z)) z < 0 := by
  let : Nonempty (Fin k) := ⟨hz.2.choose⟩
  exact (dot_gradH_ray_le hL hz hr).trans_lt (mul_neg_of_neg_of_pos (by norm_num)
    (weightSum_pos (ray_inside hL hz ⟨(pos_of_mem_ray hr).le, hr.2⟩)))

theorem deriv_radialH_le (hL : ∀ i, (L i).offset = 1) (hz : OnBoundary L z)
    (hr : r ∈ Ico (1 - rayWidth k) 1) :
    deriv (radialH L z) r ≤ -(1 / 2) * weightSum L (r • z) := by
  rw [(hasDerivAt_radialH L z r).deriv]
  exact dot_gradH_ray_le hL hz hr

theorem deriv_radialH_neg (hL : ∀ i, (L i).offset = 1) (hz : OnBoundary L z)
    (hr : r ∈ Ico (1 - rayWidth k) 1) : deriv (radialH L z) r < 0 := by
  rw [(hasDerivAt_radialH L z r).deriv]
  exact dot_gradH_ray_neg hL hz hr

theorem strictAntiOn_radialH (hL : ∀ i, (L i).offset = 1) (hz : OnBoundary L z) :
    StrictAntiOn (radialH L z) (Icc (1 - rayWidth k) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuous_radialH L z).continuousOn ?_
  rw [interior_Icc]
  exact fun r hr => deriv_radialH_neg hL hz ⟨hr.1.le, hr.2⟩

/-! ## Selecting a level on each ray -/

theorem le_radialH_left (hL : ∀ i, (L i).offset = 1) (hz : OnBoundary L z) :
    rayWidth k ^ k ≤ radialH L z (1 - rayWidth k) := by
  have hr : 1 - rayWidth k ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (rayWidth_lt_one k).le, sub_le_self _ (rayWidth_pos k).le⟩
  simpa only [sub_sub_cancel] using pow_le_radialH hL hz hr

theorem existsUnique_radius_Icc (hL : ∀ i, (L i).offset = 1) (hz : OnBoundary L z)
    (hδ : δ ∈ Icc 0 (rayWidth k ^ k)) :
    ∃! r, r ∈ Icc (1 - rayWidth k) 1 ∧ radialH L z r = δ := by
  have h : δ ∈ Icc (radialH L z 1) (radialH L z (1 - rayWidth k)) :=
    ⟨by rw [radialH_one hz]; exact hδ.1, hδ.2.trans (le_radialH_left hL hz)⟩
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc' (sub_le_self 1 (rayWidth_pos k).le)
    (continuous_radialH L z).continuousOn h
  exact ⟨r, ⟨hr, he⟩, fun _ ht =>
    (strictAntiOn_radialH hL hz).injOn ht.1 hr (ht.2.trans he.symm)⟩

theorem existsUnique_radius (hL : ∀ i, (L i).offset = 1) (hz : OnBoundary L z)
    (hδ : δ ∈ Ioo 0 (rayWidth k ^ k)) :
    ∃! r, r ∈ Icc (1 - rayWidth k) 1 ∧ radialH L z r = δ :=
  existsUnique_radius_Icc hL hz (Ioo_subset_Icc_self hδ)

/-- The radial parameter of a level. The function takes no proof arguments,
so it can be composed directly with boundary charts. -/
def radius (L : Fin k → Affine) (δ : ℝ) (z : Plane) : ℝ :=
  Classical.epsilon fun r => r ∈ Icc (1 - rayWidth k) 1 ∧ radialH L z r = δ

theorem radius_spec_Icc (hL : ∀ i, (L i).offset = 1) (hz : OnBoundary L z)
    (hδ : δ ∈ Icc 0 (rayWidth k ^ k)) :
    radius L δ z ∈ Icc (1 - rayWidth k) 1 ∧ radialH L z (radius L δ z) = δ :=
  Classical.epsilon_spec (existsUnique_radius_Icc hL hz hδ).exists

theorem radius_eq_of_eq (hL : ∀ i, (L i).offset = 1) (hz : OnBoundary L z)
    (hr : r ∈ Icc (1 - rayWidth k) 1) (he : radialH L z r = δ) : radius L δ z = r := by
  have h : radius L δ z ∈ Icc (1 - rayWidth k) 1 ∧ radialH L z (radius L δ z) = δ :=
    Classical.epsilon_spec (show ∃ t, t ∈ Icc (1 - rayWidth k) 1 ∧ radialH L z t = δ
      from ⟨r, hr, he⟩)
  exact (strictAntiOn_radialH hL hz).injOn h.1 hr (h.2.trans he.symm)

theorem radius_zero (hL : ∀ i, (L i).offset = 1) (hz : OnBoundary L z) :
    radius L 0 z = 1 :=
  radius_eq_of_eq hL hz ⟨sub_le_self 1 (rayWidth_pos k).le, le_rfl⟩ (radialH_one hz)

theorem radius_spec (hL : ∀ i, (L i).offset = 1) (hz : OnBoundary L z)
    (hδ : δ ∈ Ioo 0 (rayWidth k ^ k)) :
    radius L δ z ∈ Ioo (1 - rayWidth k) 1 ∧ radialH L z (radius L δ z) = δ := by
  obtain ⟨hr, he⟩ := radius_spec_Icc hL hz (Ioo_subset_Icc_self hδ)
  refine ⟨⟨hr.1.lt_of_ne ?_, hr.2.lt_of_ne ?_⟩, he⟩
  · intro h
    exact (hδ.2.trans_le (le_radialH_left hL hz)).ne (he.symm.trans (congrArg _ h.symm))
  · intro h
    rw [h, radialH_one hz] at he
    exact hδ.1.ne he

theorem radius_mem (hL : ∀ i, (L i).offset = 1) (hz : OnBoundary L z)
    (hδ : δ ∈ Ioo 0 (rayWidth k ^ k)) :
    radius L δ z ∈ Ioo (1 - rayWidth k) 1 :=
  (radius_spec hL hz hδ).1

theorem radialH_radius (hL : ∀ i, (L i).offset = 1) (hz : OnBoundary L z)
    (hδ : δ ∈ Ioo 0 (rayWidth k ^ k)) : radialH L z (radius L δ z) = δ :=
  (radius_spec hL hz hδ).2

theorem radius_smul_inside (hL : ∀ i, (L i).offset = 1) (hz : OnBoundary L z)
    (hδ : δ ∈ Ioo 0 (rayWidth k ^ k)) : radius L δ z • z ∈ inside L := by
  have hr := radius_mem hL hz hδ
  exact ray_inside hL hz ⟨(sub_nonneg.mpr (rayWidth_lt_one k).le).trans hr.1.le, hr.2⟩

theorem dot_gradH_radius_neg (hL : ∀ i, (L i).offset = 1) (hz : OnBoundary L z)
    (hδ : δ ∈ Ioo 0 (rayWidth k ^ k)) : dot (gradH L (radius L δ z • z)) z < 0 :=
  dot_gradH_ray_neg hL hz (Ioo_subset_Ico_self (radius_mem hL hz hδ))

/-- The level equation is a closed graph with values in a compact interval.
This gives joint continuity even at level zero and at vertex directions. -/
theorem continuousOn_radius (hL : ∀ i, (L i).offset = 1) :
    ContinuousOn (fun p : ℝ × Plane => radius L p.1 p.2)
      (Icc 0 (rayWidth k ^ k) ×ˢ {z | OnBoundary L z}) := by
  let S := Icc 0 (rayWidth k ^ k) ×ˢ {z | OnBoundary L z}
  let T := Icc (1 - rayWidth k) 1
  let f : S → T := fun p =>
    ⟨radius L p.val.1 p.val.2, (radius_spec_Icc hL p.property.2 p.property.1).1⟩
  have hf : Continuous f := by
    apply continuous_of_isClosed_graph
    have hg : f.graph = {p : S × T | radialH L p.1.val.2 p.2.val = p.1.val.1} := by
      ext ⟨p, t⟩
      change f p = t ↔ radialH L p.val.2 t.val = p.val.1
      constructor
      · rintro rfl
        exact (radius_spec_Icc hL p.property.2 p.property.1).2
      · intro he
        exact Subtype.ext (radius_eq_of_eq hL p.property.2 t.property he)
    rw [hg]
    exact isClosed_eq ((continuous_radialH_uncurry L).comp
      (continuous_fst.subtypeVal.snd.prodMk continuous_snd.subtypeVal))
      continuous_fst.subtypeVal.fst
  exact continuousOn_iff_continuous_domRestrict.mpr (continuous_subtypeVal.comp hf)

/-! ## Uniform convergence of the radial parameters -/

/-- Every factor is at least the radial gap. This estimate holds on the
whole segment, independently of the interval of strict decrease. -/
theorem one_sub_le_rpow_of_radialH_eq (hL : ∀ i, (L i).offset = 1)
    (hz : OnBoundary L z) (hr : r ∈ Icc (0 : ℝ) 1) (he : radialH L z r = δ) :
    1 - r ≤ δ ^ (1 / (k : ℝ)) := by
  have hk : k ≠ 0 := (Fin.pos hz.2.choose).ne'
  have hgap := sub_nonneg.mpr hr.2
  rw [one_div]
  calc
    _ = ((1 - r) ^ k) ^ (k : ℝ)⁻¹ := (Real.pow_rpow_inv_natCast hgap hk).symm
    _ ≤ _ := Real.rpow_le_rpow (pow_nonneg hgap k)
      ((pow_le_radialH hL hz hr).trans_eq he) (by positivity)

theorem one_sub_radius_le (hL : ∀ i, (L i).offset = 1) (hz : OnBoundary L z)
    (hδ : δ ∈ Ioo 0 (rayWidth k ^ k)) :
    1 - radius L δ z ≤ δ ^ (1 / (k : ℝ)) := by
  obtain ⟨hr, he⟩ := radius_spec hL hz hδ
  exact one_sub_le_rpow_of_radialH_eq hL hz
    ⟨(sub_nonneg.mpr (rayWidth_lt_one k).le).trans hr.1.le, hr.2.le⟩ he

theorem tendstoUniformlyOn_radius (hL : ∀ i, (L i).offset = 1) :
    TendstoUniformlyOn (fun δ z => radius L δ z) (fun _ => 1)
      (𝓝[>] 0) {z | OnBoundary L z} := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Ioo_mem_nhdsGT (pow_pos (rayWidth_pos k) k),
    Ioo_mem_nhdsGT (pow_pos hε k)] with δ hδ hδε z hz
  change OnBoundary L z at hz
  have hk := Fin.pos hz.2.choose
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (radius_mem hL hz hδ).2)]
  apply (one_sub_radius_le hL hz hδ).trans_lt
  rw [one_div]
  exact (Real.rpow_lt_rpow hδ.1.le hδε.2 (show 0 < (k : ℝ)⁻¹ by positivity)).trans_eq
    (Real.pow_rpow_inv_natCast hε.le hk.ne')

/-! ## Bounds for directional derivatives -/

theorem abs_dot_gradH_le {x : Plane} (hx : x ∈ inside L) (v : Plane) {M : ℝ}
    (hM : ∀ i, |dot (L i).slope v| ≤ M) :
    |dot (gradH L x) v| ≤ weightSum L x * M := by
  rw [dot_gradH_eq_sum, weightSum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_pos (W_pos hx i)]
  exact mul_le_mul_of_nonneg_left (hM i) (W_pos hx i).le

/-- The common weight sum cancels from the ratio, including on rays to vertices. -/
theorem abs_gradH_ratio_le_of_bound (hL : ∀ i, (L i).offset = 1) (hz : OnBoundary L z)
    (hr : r ∈ Ico (1 - rayWidth k) 1) (v : Plane) {M : ℝ}
    (hM : ∀ i, |dot (L i).slope v| ≤ M) :
    |dot (gradH L (r • z)) v / dot (gradH L (r • z)) z| ≤ 2 * M := by
  have hneg := dot_gradH_ray_neg hL hz hr
  have hS : weightSum L (r • z) ≤ 2 * |dot (gradH L (r • z)) z| := by
    rw [abs_of_neg hneg]
    linarith only [dot_gradH_ray_le hL hz hr]
  have hM0 := (abs_nonneg _).trans (hM hz.2.choose)
  have hx := ray_inside hL hz ⟨(pos_of_mem_ray hr).le, hr.2⟩
  rw [abs_div, div_le_iff₀ (abs_pos.mpr hneg.ne)]
  exact (abs_dot_gradH_le hx v hM).trans
    ((mul_le_mul_of_nonneg_right hS hM0).trans_eq (by ring))

/-- For a fixed displacement the bound uses only the affine slopes. -/
theorem abs_gradH_ratio_le (hL : ∀ i, (L i).offset = 1) (hz : OnBoundary L z)
    (hr : r ∈ Ico (1 - rayWidth k) 1) (v : Plane) :
    |dot (gradH L (r • z)) v / dot (gradH L (r • z)) z| ≤
      2 * (⨆ i, |dot (L i).slope v|) :=
  abs_gradH_ratio_le_of_bound hL hz hr v fun i =>
    le_ciSup (Set.finite_range (fun j => |dot (L j).slope v|)).bddAbove i

/-- A bound linear in the speed of a varying boundary parametrization. -/
theorem abs_gradH_ratio_le_norm (hL : ∀ i, (L i).offset = 1) (hz : OnBoundary L z)
    (hr : r ∈ Ico (1 - rayWidth k) 1) (v : Plane) :
    |dot (gradH L (r • z)) v / dot (gradH L (r • z)) z| ≤
      2 * (⨆ i, ‖dotMap (L i).slope‖) * ‖v‖ := by
  rw [mul_assoc]
  refine abs_gradH_ratio_le_of_bound hL hz hr v fun i => ?_
  have hi := le_ciSup (Set.finite_range (fun j => ‖dotMap (L j).slope‖)).bddAbove i
  simpa only [Real.norm_eq_abs, dotMap_apply] using
    ((dotMap (L i).slope).le_opNorm v).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg v))

end Periodic.Rays
