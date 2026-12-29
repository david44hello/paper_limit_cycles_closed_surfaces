-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
public import Periodic.Polygon
public import Periodic.PolygonData
public import Periodic.Corner
public import Periodic.Rays

/-!
# Level charts over polygon sides

The radial equation is analytic in the level and the direction. At a boundary
direction the chosen root is simple and lies in the interior of a fixed compact
interval. Compactness identifies the local implicit function with the chosen
radius even when the direction moves off the polygon.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped ContDiff
namespace Periodic.Oval
open Periodic.Polygon PolygonData Rays Corner

variable {k : ℕ} {L : Fin k → Affine} {x : Plane} {h t : ℝ}

/-- The radial parametrization of the level over a side. -/
def z (F : Frame k) (i : Fin k) (h t : ℝ) : Plane :=
  radius F.L h (F.p i t) • F.p i t

/-! ## The analytic root on an ambient neighborhood -/

private def equation (L : Fin k → Affine) (q : (ℝ × Plane) × ℝ) : ℝ :=
  radialH L q.1.2 q.2 - q.1.1

private theorem contDiff_equation (L : Fin k → Affine) :
    ContDiff ℝ ω (equation L) := by
  have hH := contDiff_of_deg (deg_H L) ω
  exact (hH.comp (contDiff_snd.smul contDiff_fst.snd)).sub contDiff_fst.fst

/-- The partial derivative in the radial variable is multiplication by the
directional derivative of the product along the ray. -/
private theorem invertible_radial_derivative {r : ℝ}
    (hd : dot (gradH L (r • x)) x ≠ 0) (h : ℝ) :
    ((fderiv ℝ (equation L) ((h, x), r)).comp
      (.inr ℝ (ℝ × Plane) ℝ)).IsInvertible := by
  have hf := ((contDiff_equation L).differentiable (by simp) ((h, x), r)).hasFDerivAt
  have he := (hf.comp r (hasFDerivAt_prodMk_right (h, x) r)).unique
    ((hasDerivAt_radialH L x r).sub_const h).hasFDerivAt
  rw [he]
  apply ContinuousLinearMap.IsInvertible.of_inverse
    (g := ContinuousLinearMap.toSpanSingleton ℝ (dot (gradH L (r • x)) x)⁻¹)
  · ext
    simp [hd]
  · ext
    simp [hd]

/-- Nearby roots in the full closed interval must belong to the implicit
branch. Away from the base root the equation stays nonzero locally. -/
private theorem eventually_all_roots
    (hL : ∀ j, (L j).offset = 1) (hx : OnBoundary L x)
    {g : ℝ × Plane → ℝ}
    (hg : ∀ᶠ q in 𝓝 ((h, x), radius L h x), equation L q = 0 → g q.1 = q.2) :
    ∀ᶠ u : ℝ × Plane in 𝓝 (h, x), ∀ r ∈ Icc (1 - rayWidth k) 1,
      radialH L u.2 r = u.1 → g u = r := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro r hr
  by_cases he : radialH L x r = h
  · rw [← radius_eq_of_eq hL hx hr he]
    filter_upwards [hg] with q hq hroot
    exact hq (sub_eq_zero.mpr hroot)
  · have hn : equation L ((h, x), r) ≠ 0 := sub_ne_zero.mpr he
    filter_upwards [(contDiff_equation L).continuous.continuousAt.eventually_ne hn]
      with q hq hroot
    exact (hq (sub_eq_zero.mpr hroot)).elim

/-- Even for directions outside the boundary, the epsilon choice agrees
locally with the analytic branch and solves the level equation. -/
private theorem radius_germ (hL : ∀ j, (L j).offset = 1) (hx : OnBoundary L x)
    (hh : h ∈ Ioo 0 (rayWidth k ^ k)) :
    AnalyticAt ℝ (fun u : ℝ × Plane => radius L u.1 u.2) (h, x) ∧
      ∀ᶠ u : ℝ × Plane in 𝓝 (h, x), radialH L u.2 (radius L u.1 u.2) = u.1 := by
  let r := radius L h x
  have hf := (contDiff_equation L).contDiffAt (x := ((h, x), r))
  have hd := invertible_radial_derivative (dot_gradH_radius_neg hL hx hh).ne h
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let g := hf.implicitFunction hn hd
  have ha : AnalyticAt ℝ g (h, x) := (hf.contDiffAt_implicitFunction hn hd).analyticAt
  have hzero : equation L ((h, x), r) = 0 := sub_eq_zero.mpr (radialH_radius hL hx hh)
  have hlocal : ∀ᶠ q in 𝓝 ((h, x), r), equation L q = 0 → g q.1 = q.2 := by
    filter_upwards [hf.eventually_apply_eq_iff_implicitFunction hn hd] with q hq he
    exact hq.mp (he.trans hzero.symm)
  have hmem : ∀ᶠ u in 𝓝 (h, x), g u ∈ Ioo (1 - rayWidth k) 1 := by
    have hgr : g (h, x) = r := hf.implicitFunction_apply_self hn hd
    exact ha.continuousAt.eventually (isOpen_Ioo.eventually_mem (hgr.symm ▸ radius_mem hL hx hh))
  have hsolve : ∀ᶠ u : ℝ × Plane in 𝓝 (h, x),
      radialH L u.2 (radius L u.1 u.2) = u.1 ∧ g u = radius L u.1 u.2 := by
    filter_upwards [hmem, hf.eventually_apply_implicitFunction hn hd,
      eventually_all_roots hL hx hlocal] with u hu he hall
    have hex : ∃ s, s ∈ Icc (1 - rayWidth k) 1 ∧ radialH L u.2 s = u.1 :=
      ⟨g u, Ioo_subset_Icc_self hu, sub_eq_zero.mp (he.trans hzero)⟩
    have hs := Classical.epsilon_spec hex
    exact ⟨hs.2, hall _ hs.1 hs.2⟩
  exact ⟨ha.congr (hsolve.mono fun _ hu => hu.2), hsolve.mono fun _ hu => hu.1⟩

theorem analyticAt_radius (hL : ∀ j, (L j).offset = 1) (hx : OnBoundary L x)
    (hh : h ∈ Ioo 0 (rayWidth k ^ k)) :
    AnalyticAt ℝ (fun u : ℝ × Plane => radius L u.1 u.2) (h, x) :=
  (radius_germ hL hx hh).1

theorem eventually_radialH_radius (hL : ∀ j, (L j).offset = 1) (hx : OnBoundary L x)
    (hh : h ∈ Ioo 0 (rayWidth k ^ k)) :
    ∀ᶠ u : ℝ × Plane in 𝓝 (h, x), radialH L u.2 (radius L u.1 u.2) = u.1 :=
  (radius_germ hL hx hh).2

/-- Implicit differentiation along a path with varying level and direction. -/
theorem hasDerivAt_radius_comp (hL : ∀ j, (L j).offset = 1)
    {a : ℝ → ℝ} {γ : ℝ → Plane} {a' : ℝ} {v : Plane}
    (ha : HasDerivAt a a' t) (hγ : HasDerivAt γ v t)
    (hx : OnBoundary L (γ t)) (hh : a t ∈ Ioo 0 (rayWidth k ^ k)) :
    HasDerivAt (fun s => radius L (a s) (γ s))
      ((a' - radius L (a t) (γ t) * dot (gradH L (radius L (a t) (γ t) • γ t)) v) /
        dot (gradH L (radius L (a t) (γ t) • γ t)) (γ t)) t := by
  let ρ := fun s => radius L (a s) (γ s)
  have hpath := ha.prodMk hγ
  have hρ : HasDerivAt ρ (deriv ρ t) t :=
    ((analyticAt_radius hL hx hh).differentiableAt.comp t
      (g := fun u : ℝ × Plane => radius L u.1 u.2) hpath.differentiableAt).hasDerivAt
  have he : (fun s => radialH L (γ s) (ρ s)) =ᶠ[𝓝 t] a :=
    hpath.continuousAt.eventually (eventually_radialH_radius hL hx hh)
  have hd := (hasDerivAt_radialH_comp L hγ hρ).unique (ha.congr_of_eventuallyEq he)
  exact hρ.congr_deriv ((eq_div_iff (dot_gradH_radius_neg hL hx hh).ne).mpr
    (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans hd)))

/-! ## Charts and their partial derivatives -/

variable (F : Frame k) (i : Fin k)

theorem onBoundary_p (ht : t ∈ Icc (0 : ℝ) 1) : OnBoundary F.L (F.p i t) :=
  ⟨fun j => F.L_p_nonneg i j ht, i, F.L_p i t⟩

theorem analyticAt_p (t : ℝ) : AnalyticAt ℝ (F.p i) t := by
  unfold Frame.p
  fun_prop

theorem analyticAt_z (hh : h ∈ Ioo 0 (rayWidth k ^ k)) (ht : t ∈ Icc (0 : ℝ) 1) :
    AnalyticAt ℝ (fun q : ℝ × ℝ => z F i q.1 q.2) (h, t) := by
  have hp : AnalyticAt ℝ (fun q : ℝ × ℝ => F.p i q.2) (h, t) :=
    (analyticAt_p F i t).comp_of_eq analyticAt_snd rfl
  have hr := analyticAt_radius F.offset (onBoundary_p F i ht) hh
  exact (hr.comp_of_eq (analyticAt_fst.prod hp) rfl).smul hp

theorem H_z (hh : h ∈ Ioo 0 (rayWidth k ^ k)) (ht : t ∈ Icc (0 : ℝ) 1) :
    H F.L (z F i h t).1 (z F i h t).2 = h :=
  radialH_radius F.offset (onBoundary_p F i ht) hh

theorem z_mem_inside (hh : h ∈ Ioo 0 (rayWidth k ^ k)) (ht : t ∈ Icc (0 : ℝ) 1) :
    z F i h t ∈ inside F.L :=
  radius_smul_inside F.offset (onBoundary_p F i ht) hh

theorem z_one_eq_z_zero (h : ℝ) : z F i h 1 = z F (nextIndex i) h 0 := by
  simp only [z, F.p_one_eq_p_zero]

theorem z_level_zero (ht : t ∈ Icc (0 : ℝ) 1) : z F i 0 t = F.p i t := by
  rw [z, radius_zero F.offset (onBoundary_p F i ht), one_smul]

/-- The coefficient of the radial correction to the side velocity. -/
def ratio (h t : ℝ) : ℝ :=
  dot (gradH F.L (z F i h t)) (F.b i - F.a i) / dot (gradH F.L (z F i h t)) (F.p i t)

theorem dot_gradH_z_neg (hh : h ∈ Ioo 0 (rayWidth k ^ k)) (ht : t ∈ Icc (0 : ℝ) 1) :
    dot (gradH F.L (z F i h t)) (F.p i t) < 0 :=
  dot_gradH_radius_neg F.offset (onBoundary_p F i ht) hh

/-- The side derivative is a two-sided derivative, including at both vertices. -/
theorem hasDerivAt_z_t (hh : h ∈ Ioo 0 (rayWidth k ^ k)) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (z F i h)
      (radius F.L h (F.p i t) • ((F.b i - F.a i) - ratio F i h t • F.p i t)) t := by
  have hp := F.hasDerivAt_p i t
  have hr := hasDerivAt_radius_comp F.offset (hasDerivAt_const t h) hp
    (onBoundary_p F i ht) hh
  refine (hr.smul hp).congr_deriv ?_
  rw [zero_sub, neg_div, mul_div_assoc, neg_smul, ← sub_eq_add_neg, ← smul_smul, ← smul_sub]
  rfl

theorem hasDerivAt_z_h (hh : h ∈ Ioo 0 (rayWidth k ^ k)) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun a => z F i a t)
      ((dot (gradH F.L (z F i h t)) (F.p i t))⁻¹ • F.p i t) h := by
  have hr := hasDerivAt_radius_comp F.offset (hasDerivAt_id' h) (hasDerivAt_const h (F.p i t))
    (onBoundary_p F i ht) hh
  refine (hr.smul_const (F.p i t)).congr_deriv ?_
  simp [dot, z, one_div]

theorem deriv_z_t (hh : h ∈ Ioo 0 (rayWidth k ^ k)) (ht : t ∈ Icc (0 : ℝ) 1) :
    deriv (z F i h) t =
      radius F.L h (F.p i t) • ((F.b i - F.a i) - ratio F i h t • F.p i t) :=
  (hasDerivAt_z_t F i hh ht).deriv

theorem deriv_z_h (hh : h ∈ Ioo 0 (rayWidth k ^ k)) (ht : t ∈ Icc (0 : ℝ) 1) :
    deriv (fun a => z F i a t) h = (dot (gradH F.L (z F i h t)) (F.p i t))⁻¹ • F.p i t :=
  (hasDerivAt_z_h F i hh ht).deriv

/-- The tangent keeps the orientation of its side and never vanishes. -/
theorem det_z_deriv_z_t (hh : h ∈ Ioo 0 (rayWidth k ^ k)) (ht : t ∈ Icc (0 : ℝ) 1) :
    det (z F i h t) (deriv (z F i h) t) =
      radius F.L h (F.p i t) ^ 2 * det (F.a i) (F.b i) := by
  rw [deriv_z_t F i hh ht, ← F.det_p i t]
  unfold z
  simp only [det, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
  ring

theorem det_z_deriv_z_t_pos (hh : h ∈ Ioo 0 (rayWidth k ^ k)) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < det (z F i h t) (deriv (z F i h) t) := by
  have hr := radius_mem F.offset (onBoundary_p F i ht) hh
  rw [det_z_deriv_z_t F i hh ht]
  exact mul_pos (pow_pos (pos_of_mem_ray (Ioo_subset_Ico_self hr)) _) (F.det_pos i)

theorem deriv_z_t_ne_zero (hh : h ∈ Ioo 0 (rayWidth k ^ k)) (ht : t ∈ Icc (0 : ℝ) 1) :
    deriv (z F i h) t ≠ 0 := by
  intro he
  have hd := det_z_deriv_z_t_pos F i hh ht
  simp [he, det] at hd

/-- The two chart directions are transverse. Increasing the level moves
inwards, so the ordered pair of partial derivatives has negative determinant. -/
theorem det_deriv_z_h_deriv_z_t_neg (hh : h ∈ Ioo 0 (rayWidth k ^ k))
    (ht : t ∈ Icc (0 : ℝ) 1) :
    det (deriv (fun a => z F i a t) h) (deriv (z F i h) t) < 0 := by
  have hr := radius_mem F.offset (onBoundary_p F i ht) hh
  have hpos := pos_of_mem_ray (Ioo_subset_Ico_self hr)
  rw [deriv_z_h F i hh ht, deriv_z_t F i hh ht]
  refine lt_of_eq_of_lt ?_ (mul_neg_of_neg_of_pos (inv_lt_zero'.mpr (dot_gradH_z_neg F i hh ht))
    (mul_pos hpos (F.det_p_pos i t)))
  simp only [det, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
  ring

/-! ## Uniform bounds through the corners -/

theorem norm_p_le (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖F.p i t‖ ≤ max ‖F.a i‖ ‖F.b i‖ := by
  have h₁ := sub_nonneg.mpr ht.2
  refine (norm_add_le ((1 - t) • F.a i) (t • F.b i)).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg h₁, Real.norm_of_nonneg ht.1]
  refine (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ ‖F.b i‖) h₁)
    (mul_le_mul_of_nonneg_left (le_max_right ‖F.a i‖ _) ht.1)).trans ?_
  rw [← add_mul, sub_add_cancel, one_mul]

theorem abs_ratio_le (hh : h ∈ Ioo 0 (rayWidth k ^ k)) (ht : t ∈ Icc (0 : ℝ) 1) :
    |ratio F i h t| ≤ 2 * (⨆ j, |dot (F.L j).slope (F.b i - F.a i)|) := by
  have hx := onBoundary_p F i ht
  exact abs_gradH_ratio_le F.offset hx (Ioo_subset_Ico_self (radius_mem F.offset hx hh)) _

/-- A bound depending only on the frame and the side. -/
def speedBound : ℝ :=
  ‖F.b i - F.a i‖ +
    2 * (⨆ j, |dot (F.L j).slope (F.b i - F.a i)|) * max ‖F.a i‖ ‖F.b i‖

theorem norm_deriv_z_t_le (hh : h ∈ Ioo 0 (rayWidth k ^ k)) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖deriv (z F i h) t‖ ≤ speedBound F i := by
  have hr := radius_mem F.offset (onBoundary_p F i ht) hh
  have hpos := pos_of_mem_ray (Ioo_subset_Ico_self hr)
  rw [deriv_z_t F i hh ht, norm_smul, Real.norm_of_nonneg hpos.le]
  refine (mul_le_of_le_one_left (norm_nonneg _) hr.2.le).trans ((norm_sub_le _ _).trans ?_)
  rw [norm_smul, Real.norm_eq_abs]
  have hb := abs_ratio_le F i hh ht
  exact add_le_add le_rfl (mul_le_mul hb (norm_p_le F i ht) (norm_nonneg _)
    ((abs_nonneg _).trans hb))

theorem exists_uniform_speed_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (j : Fin k) (h t : ℝ), h ∈ Ioo 0 (rayWidth k ^ k) →
      t ∈ Icc (0 : ℝ) 1 → ‖deriv (z F j h) t‖ ≤ C := by
  obtain ⟨M, hM⟩ := (Set.finite_range (speedBound F)).bddAbove
  exact ⟨max 1 M, lt_max_of_lt_left zero_lt_one, fun j _ _ hh ht =>
    (norm_deriv_z_t_le F j hh ht).trans ((hM (mem_range_self j)).trans (le_max_right _ _))⟩

/-! ## Convergence to the polygon -/

private theorem continuous_p : Continuous (F.p i) :=
  continuous_iff_continuousAt.mpr fun s => (F.hasDerivAt_p i s).continuousAt

private theorem continuousOn_side_radius :
    ContinuousOn (fun q : ℝ × ℝ => radius F.L q.1 (F.p i q.2))
      (Icc 0 (rayWidth k ^ k) ×ˢ Icc 0 1) := by
  have hp : Continuous (fun q : ℝ × ℝ => (q.1, F.p i q.2)) :=
    continuous_fst.prodMk ((continuous_p F i).comp continuous_snd)
  have hm : MapsTo (fun q : ℝ × ℝ => (q.1, F.p i q.2))
      (Icc 0 (rayWidth k ^ k) ×ˢ Icc 0 1)
      (Icc 0 (rayWidth k ^ k) ×ˢ {x | OnBoundary F.L x}) := by
    intro q hq
    exact ⟨hq.1, onBoundary_p F i hq.2⟩
  have hc := (continuousOn_radius F.offset).comp hp.continuousOn hm
  exact hc

/-- Continuity includes level zero, even at vertex directions. -/
theorem continuousOn_z :
    ContinuousOn (Function.uncurry (z F i)) (Icc 0 (rayWidth k ^ k) ×ˢ Icc 0 1) :=
  (continuousOn_side_radius F i).smul ((continuous_p F i).comp continuous_snd).continuousOn

/-- Joint continuity on a compact side interval gives uniform convergence
as the level decreases to zero. -/
private theorem uniform_limit_of_continuousOn {w : ℝ} (hw : 0 < w)
    {K : Set ℝ} (hK : IsCompact K) {f : ℝ → ℝ → Plane}
    (hf : ContinuousOn (Function.uncurry f) (Ico 0 w ×ˢ K)) :
    TendstoUniformlyOn f (f 0) (𝓝[>] 0) K := by
  have hc : ContinuousOn (Function.uncurry f) (Icc 0 (w / 2) ×ˢ K) :=
    hf.mono (fun _ hq => ⟨⟨hq.1.1, hq.1.2.trans_lt (half_lt_self hw)⟩, hq.2⟩)
  have hu := (isCompact_Icc.prod hK).uniformContinuousOn_of_continuous hc
  have h₀ : (0 : ℝ) ∈ Icc 0 (w / 2) := ⟨le_rfl, (half_pos hw).le⟩
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 (w / 2)] 0 :=
    nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT (half_pos hw)) Ioo_subset_Icc_self)
  exact fun u hu' => (hu.tendstoUniformlyOn h₀ u hu').filter_mono hle

theorem tendstoUniformlyOn_z :
    TendstoUniformlyOn (z F i) (F.p i) (𝓝[>] 0) (Icc 0 1) := by
  have hc : ContinuousOn (Function.uncurry (z F i)) (Ico 0 (rayWidth k ^ k) ×ˢ Icc 0 1) :=
    (continuousOn_z F i).mono (fun _ hq => ⟨Ico_subset_Icc_self hq.1, hq.2⟩)
  exact (uniform_limit_of_continuousOn (pow_pos (rayWidth_pos k) k) isCompact_Icc hc).congr_right
    (fun _ ht => z_level_zero F i ht)

theorem tendsto_z (ht : t ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun a => z F i a t) (𝓝[>] 0) (𝓝 (F.p i t)) :=
  (tendstoUniformlyOn_z F i).tendsto_at ht

/-- At level zero the radial derivative is strictly negative on each open
side since all the other affine factors are positive. -/
theorem dot_gradH_p_neg (ht : t ∈ Ioo (0 : ℝ) 1) :
    dot (gradH F.L (F.p i t)) (F.p i t) < 0 := by
  have he := F.L_p i t
  change dot (F.L i).slope (F.p i t) + (F.L i).offset = 0 at he
  rw [F.offset] at he
  rw [gradH_on_side F.L (F.p i t) (F.L_p i t), dot_smul_left]
  exact mul_neg_of_pos_of_neg (F.W_p_pos i ht) (by linarith)

theorem dot_gradH_p_velocity (t : ℝ) :
    dot (gradH F.L (F.p i t)) (F.b i - F.a i) = 0 := by
  have he := hasDerivAt_H F.L (F.hasDerivAt_p i t)
  exact he.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall (F.H_p i)))

theorem deriv_z_t_level_zero (ht : t ∈ Ioo (0 : ℝ) 1) :
    deriv (z F i 0) t = F.b i - F.a i := by
  have he : z F i 0 =ᶠ[𝓝 t] F.p i := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact z_level_zero F i (Ioo_subset_Icc_self hs)
  exact ((F.hasDerivAt_p i t).congr_of_eventuallyEq he).deriv

/-- The velocity formula extends continuously to level zero over an open side. -/
theorem continuousOn_deriv_z_t :
    ContinuousOn (fun q : ℝ × ℝ => deriv (z F i q.1) q.2)
      (Ico 0 (rayWidth k ^ k) ×ˢ Ioo 0 1) := by
  let S := Ico 0 (rayWidth k ^ k) ×ˢ Ioo (0 : ℝ) 1
  have hs : S ⊆ Icc 0 (rayWidth k ^ k) ×ˢ Icc 0 1 :=
    fun _ hq => ⟨Ico_subset_Icc_self hq.1, Ioo_subset_Icc_self hq.2⟩
  have hp : ContinuousOn (fun q : ℝ × ℝ => F.p i q.2) S :=
    ((continuous_p F i).comp continuous_snd).continuousOn
  have hg : Continuous (gradH F.L) :=
    (contDiff_of_deg (fieldDeg_gradH F.L).1 0).continuous.prodMk
      (contDiff_of_deg (fieldDeg_gradH F.L).2 0).continuous
  have hg' : ContinuousOn (fun q : ℝ × ℝ => gradH F.L (z F i q.1 q.2)) S :=
    hg.comp_continuousOn ((continuousOn_z F i).mono hs)
  have hn : ∀ q ∈ S, dot (gradH F.L (z F i q.1 q.2)) (F.p i q.2) ≠ 0 := by
    rintro ⟨a, s⟩ ⟨ha, hst⟩
    change a ∈ Ico 0 (rayWidth k ^ k) at ha
    rcases ha.1.eq_or_lt with rfl | hpos
    · change dot (gradH F.L (z F i 0 s)) (F.p i s) ≠ 0
      rw [z_level_zero F i (Ioo_subset_Icc_self hst)]
      exact (dot_gradH_p_neg F i hst).ne
    · exact (dot_gradH_z_neg F i ⟨hpos, ha.2⟩ (Ioo_subset_Icc_self hst)).ne
  have hratio : ContinuousOn (fun q : ℝ × ℝ => ratio F i q.1 q.2) S :=
    ((hg'.fst.mul continuousOn_const).add (hg'.snd.mul continuousOn_const)).div
      ((hg'.fst.mul hp.fst).add (hg'.snd.mul hp.snd)) hn
  have hv : ContinuousOn (fun _ : ℝ × ℝ => F.b i - F.a i) S := continuousOn_const
  refine (((continuousOn_side_radius F i).mono hs).smul (hv.sub (hratio.smul hp))).congr ?_
  rintro ⟨a, s⟩ ⟨ha, hst⟩
  change a ∈ Ico 0 (rayWidth k ^ k) at ha
  rcases ha.1.eq_or_lt with rfl | hpos
  · have ht' := Ioo_subset_Icc_self hst
    change deriv (z F i 0) s =
      radius F.L 0 (F.p i s) • ((F.b i - F.a i) - ratio F i 0 s • F.p i s)
    rw [deriv_z_t_level_zero F i hst, ratio, z_level_zero F i ht',
      dot_gradH_p_velocity, zero_div, zero_smul, sub_zero,
      radius_zero F.offset (onBoundary_p F i ht'), one_smul]
  · exact deriv_z_t F i ⟨hpos, ha.2⟩ (Ioo_subset_Icc_self hst)

/-- Uniform convergence of tangents on compact subsets of the open side. -/
theorem tendstoUniformlyOn_deriv_z_t {K : Set ℝ} (hK : IsCompact K) (hsub : K ⊆ Ioo 0 1) :
    TendstoUniformlyOn (fun h => deriv (z F i h)) (fun _ => F.b i - F.a i) (𝓝[>] 0) K := by
  have hc : ContinuousOn (Function.uncurry (fun h => deriv (z F i h)))
      (Ico 0 (rayWidth k ^ k) ×ˢ K) :=
    (continuousOn_deriv_z_t F i).mono (fun _ hq => ⟨hq.1, hsub hq.2⟩)
  exact (uniform_limit_of_continuousOn (pow_pos (rayWidth_pos k) k) hK hc).congr_right
    (fun _ ht => deriv_z_t_level_zero F i (hsub ht))

theorem tendsto_deriv_z_t (ht : t ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun h => deriv (z F i h) t) (𝓝[>] 0) (𝓝 (F.b i - F.a i)) :=
  (tendstoUniformlyOn_deriv_z_t F i isCompact_singleton
    (singleton_subset_iff.mpr ht)).tendsto_at (mem_singleton t)

end Periodic.Oval
