-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
@[expose] public section
noncomputable section

open Real Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Periodic.Tilt

/-- The affine tilt of the displacement of a return map. -/
def L (E : ℝ → ℝ) (τ x : ℝ) : ℝ := (1 - τ) * x - (1 + τ) * E x

/-- Every preimage of the specified value in the set is regular. -/
def RegularValueOn (f : ℝ → ℝ) (s : Set ℝ) (c : ℝ) : Prop :=
  ∀ x ∈ s, f x = c → deriv f x ≠ 0

/-- At least `N` regular preimages of `c`, listed from left to right.
Other preimages need not be regular. -/
def HasRegularLevel (f : ℝ → ℝ) (s : Set ℝ) (c : ℝ) (N : ℕ) : Prop :=
  ∃ x : Fin N → ℝ, StrictMono x ∧ ∀ i, x i ∈ s ∧ f (x i) = c ∧ deriv f (x i) ≠ 0

variable {f E : ℝ → ℝ} {s : Set ℝ} {l r c : ℝ} {N : ℕ}

/-- In dimension one the determinant of the differential is the scalar derivative.
Sard's null-image theorem therefore gives density without a regularity assumption
beyond differentiability at the points of the set. -/
theorem dense_regularValues (hf : ∀ x ∈ s, DifferentiableAt ℝ f x) :
    Dense {c | RegularValueOn f s c} := by
  let C := {x | x ∈ s ∧ deriv f x = 0}
  have hnull : volume (f '' C) = 0 := by
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun x hx => (hf x hx.1).hasDerivAt.hasDerivWithinAt.hasFDerivWithinAt) ?_
    intro x hx
    simpa only [ContinuousLinearMap.det_toSpanSingleton] using hx.2
  apply volume.dense_of_ae
  filter_upwards [compl_mem_ae_iff.mpr hnull] with y hy
  exact fun x hx hxy hd => hy ⟨x, ⟨hx, hd⟩, hxy⟩

/-- Sorting does not lose any of the selected preimages. -/
theorem HasRegularLevel.of_injective {x : Fin N → ℝ} (hinj : Function.Injective x)
    (hx : ∀ i, x i ∈ s ∧ f (x i) = c ∧ deriv f (x i) ≠ 0) :
    HasRegularLevel f s c N := by
  let t := Finset.univ.image x
  have ht : t.card = N := by simp [t, Finset.card_image_of_injective _ hinj]
  refine ⟨t.orderEmbOfFin ht, (t.orderEmbOfFin ht).strictMono, fun i => ?_⟩
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (t.orderEmbOfFin_mem ht i)
  rw [← hj]
  exact hx j

/-- On an interval with nonnegative left endpoint all selected preimages
are positive. -/
theorem HasRegularLevel.positive (h : HasRegularLevel f (Ioo l r) c N) (hl : 0 ≤ l) :
    ∃ x : Fin N → ℝ, StrictMono x ∧
      ∀ i, x i ∈ Ioo l r ∧ 0 < x i ∧ f (x i) = c ∧ deriv f (x i) ≠ 0 := by
  obtain ⟨x, hm, hx⟩ := h
  exact ⟨x, hm, fun i => ⟨(hx i).1, hl.trans_lt (hx i).1.1, (hx i).2⟩⟩

section Persistence

variable {α : Type*} {p : Filter α} {G : α → ℝ → ℝ} {v : α → ℝ}

/-- A regular preimage persists in any prescribed neighborhood. Pointwise
convergence suffices for the two values bracketing the level. We only need
the perturbed derivatives to stay nonzero near the preimage. -/
theorem eventually_regular_preimage {x : ℝ} (hs : s ∈ 𝓝 x)
    (hx : f x = c) (hd : deriv f x ≠ 0)
    (hG : ∀ z ∈ s, Tendsto (fun a => G a z) p (𝓝 (f z)))
    (hv : Tendsto v p (𝓝 c))
    (hdG : ∀ᶠ q in p ×ˢ 𝓝 x, deriv (G q.1) q.2 ≠ 0) :
    ∀ᶠ a in p, ∃ z ∈ s, G a z = v a ∧ deriv (G a) z ≠ 0 := by
  obtain ⟨P, hP, Q, hQ, hne⟩ := eventually_prod_iff.mp hdG
  obtain ⟨u, w, hxI, hI⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hs hQ)
  have hnb : Ioo u w ∈ 𝓝 x := isOpen_Ioo.mem_nhds hxI
  -- A nonzero derivative rules out both kinds of local extremum.
  have hlow : ∃ z ∈ Ioo u w, f z < c := by
    by_contra! h
    apply hd
    apply IsLocalMin.deriv_eq_zero
    exact mem_of_superset hnb fun z hz => hx ▸ h z hz
  have hhigh : ∃ z ∈ Ioo u w, c < f z := by
    by_contra! h
    apply hd
    apply IsLocalMax.deriv_eq_zero
    exact mem_of_superset hnb fun z hz => hx ▸ h z hz
  obtain ⟨a, ha, hfa⟩ := hlow
  obtain ⟨b, hb, hfb⟩ := hhigh
  filter_upwards [hP, (hG a (hI ha).1).eventually_lt hv hfa,
    hv.eventually_lt (hG b (hI hb).1) hfb] with t ht hat hbt
  have hd' : ∀ z ∈ Ioo u w, deriv (G t) z ≠ 0 := fun _ hz => hne ht (hI hz).2
  have hc : ContinuousOn (G t) (Ioo u w) := fun z hz =>
    (differentiableAt_of_deriv_ne_zero (hd' z hz)).continuousAt.continuousWithinAt
  obtain ⟨z, hz, he⟩ := isPreconnected_Ioo.intermediate_value ha hb hc
    (show v t ∈ Icc (G t a) (G t b) from ⟨hat.le, hbt.le⟩)
  exact ⟨z, (hI hz).1, he, hd' z hz⟩

/-- Separate the chosen preimages before perturbing them, so a single
perturbed preimage cannot be counted twice. -/
theorem HasRegularLevel.eventually_of_local (h : HasRegularLevel f s c N)
    (hs : IsOpen s) (hG : ∀ z ∈ s, Tendsto (fun a => G a z) p (𝓝 (f z)))
    (hv : Tendsto v p (𝓝 c))
    (hdG : ∀ x ∈ s, f x = c → deriv f x ≠ 0 →
      ∀ᶠ q in p ×ˢ 𝓝 x, deriv (G q.1) q.2 ≠ 0) :
    ∀ᶠ a in p, HasRegularLevel (G a) s (v a) N := by
  obtain ⟨x, hmono, hx⟩ := h
  obtain ⟨U, hU, hdis⟩ := (finite_range x).t2_separation
  have heach (i : Fin N) : ∀ᶠ a in p, ∃ z ∈ s ∩ U (x i),
      G a z = v a ∧ deriv (G a) z ≠ 0 := by
    obtain ⟨hi, hfi, hdi⟩ := hx i
    exact eventually_regular_preimage
      (inter_mem (hs.mem_nhds hi) ((hU _).2.mem_nhds (hU _).1)) hfi hdi
      (fun z hz => hG z hz.1) hv (hdG _ hi hfi hdi)
  filter_upwards [eventually_all.mpr heach] with a ha
  choose z hz hreg using ha
  refine HasRegularLevel.of_injective (x := z) ?_ fun i => ⟨(hz i).1, hreg i⟩
  intro i j hij
  by_contra hne
  have hd := hdis (mem_range_self i) (mem_range_self j) (hmono.injective.ne hne)
  exact disjoint_left.mp hd (hz i).2 (hij.symm ▸ (hz j).2)

/-- Persistence under uniform C¹ convergence, allowing the target level to
move as well. The reference derivative only needs to be continuous on the
open set in which the preimages are sought. -/
theorem HasRegularLevel.eventually (h : HasRegularLevel f s c N)
    (hs : IsOpen s) (hf : ContinuousOn (deriv f) s)
    (hG : TendstoUniformlyOn G f p s)
    (hdG : TendstoUniformlyOn (fun a => deriv (G a)) (deriv f) p s)
    (hv : Tendsto v p (𝓝 c)) :
    ∀ᶠ a in p, HasRegularLevel (G a) s (v a) N := by
  refine h.eventually_of_local hs (fun _ hz => hG.tendsto_at hz) hv ?_
  intro x hx _ hd
  have hu : TendstoUniformlyOn (fun q : α × ℝ => deriv (G q.1)) (deriv f)
      (p ×ˢ 𝓝 x) s := fun u h => tendsto_fst.eventually (hdG u h)
  have ht : Tendsto (@Prod.snd α ℝ) (p ×ˢ 𝓝 x) (𝓝[s] x) := by
    rw [nhdsWithin_eq_nhds.mpr (hs.mem_nhds hx)]
    exact tendsto_snd
  exact (hu.tendsto_comp (hf x hx) ht).eventually_ne hd

private theorem uniform_of_error_bound {F : ℝ → ℝ → ℝ}
    (h : ∀ δ > 0, ∀ x ∈ s, |F δ x - f x| < δ) :
    TendstoUniformlyOn F f (𝓝[>] 0) s := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε)]
    with δ hδ hδε
  intro x hx
  rw [dist_comm, Real.dist_eq]
  exact (h δ hδ x hx).trans hδε

/-- A single positive tolerance for the function, its derivative and a
possibly varying target value suffices for all the selected preimages. -/
theorem HasRegularLevel.exists_tolerance (h : HasRegularLevel f s c N)
    (hs : IsOpen s) (hf : ContinuousOn (deriv f) s) :
    ∃ δ > 0, ∀ (g : ℝ → ℝ) (d : ℝ), |d - c| < δ →
      (∀ x ∈ s, |g x - f x| < δ) →
      (∀ x ∈ s, |deriv g x - deriv f x| < δ) → HasRegularLevel g s d N := by
  by_contra! hbad
  choose! F w hw hF hdF hfail using hbad
  have hw' : Tendsto w (𝓝[>] 0) (𝓝 c) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε)]
      with δ hδ hδε
    rw [Real.dist_eq]
    exact (hw δ hδ).trans hδε
  have hp := h.eventually hs hf (uniform_of_error_bound hF)
    (uniform_of_error_bound hdF) hw'
  have hpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, hδ, hgood⟩ := (hpos.and hp).exists
  exact hfail δ hδ hgood

/-- On a compact set, regularity of an entire level persists. Compactness
gives a positive lower bound on the sum of the distance to the level and
the absolute derivative, even if the original level is empty. -/
theorem RegularValueOn.exists_tolerance (h : RegularValueOn f s c)
    (hs : IsCompact s) (hf : ContinuousOn f s) (hd : ContinuousOn (deriv f) s) :
    ∃ δ > 0, ∀ (g : ℝ → ℝ) (d : ℝ), |d - c| < δ →
      (∀ x ∈ s, |g x - f x| < δ) →
      (∀ x ∈ s, |deriv g x - deriv f x| < δ) → RegularValueOn g s d := by
  have hpos (x : ℝ) (hx : x ∈ s) : 0 < |f x - c| + |deriv f x| := by
    by_cases he : f x = c
    · exact add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.mpr (h x hx he))
    · exact add_pos_of_pos_of_nonneg (abs_pos.mpr (sub_ne_zero.mpr he)) (abs_nonneg _)
  obtain ⟨b, hb, hbound⟩ := hs.exists_forall_le'
    (((hf.sub continuousOn_const).abs).add hd.abs) hpos
  refine ⟨b / 3, by positivity, fun g d hdc hg hdg x hx he hz => ?_⟩
  have h₁ := hg x hx
  have h₂ := hdg x hx
  rw [he, abs_sub_comm] at h₁
  rw [hz, zero_sub, abs_neg] at h₂
  have h₃ : b ≤ |f x - c| + |deriv f x| := hbound x hx
  linarith [abs_sub_le (f x) d c]

/-- Uniform C¹ convergence on a compact set preserves regular values,
including for a converging family of target values. -/
theorem RegularValueOn.eventually (h : RegularValueOn f s c)
    (hs : IsCompact s) (hf : ContinuousOn f s) (hd : ContinuousOn (deriv f) s)
    (hG : TendstoUniformlyOn G f p s)
    (hdG : TendstoUniformlyOn (fun a => deriv (G a)) (deriv f) p s)
    (hv : Tendsto v p (𝓝 c)) :
    ∀ᶠ a in p, RegularValueOn (G a) s (v a) := by
  obtain ⟨δ, hδ, ht⟩ := h.exists_tolerance hs hf hd
  filter_upwards [Metric.tendsto_nhds.mp hv δ hδ,
    Metric.tendstoUniformlyOn_iff.mp hG δ hδ,
    Metric.tendstoUniformlyOn_iff.mp hdG δ hδ] with a ha h₁ h₂
  refine ht _ _ (by rwa [← Real.dist_eq]) ?_ ?_
  · intro x hx
    rw [← Real.dist_eq, dist_comm]
    exact h₁ x hx
  · intro x hx
    rw [← Real.dist_eq, dist_comm]
    exact h₂ x hx

/-- Simultaneous persistence on the interior of a compact interval from a
single C² bound. This form allows successive choices of small parameters. -/
theorem exists_tolerance_of_contDiffOn {M : ℕ} (hf : ContDiffOn ℝ 2 f (Ioo l r))
    (h : HasRegularLevel f (Ioo l r) c N)
    (hd : HasRegularLevel (deriv f) (Ioo l r) 0 M) :
    ∃ δ > 0, ∀ (g : ℝ → ℝ) (d : ℝ), |d - c| < δ →
      (∀ x ∈ Icc l r, |g x - f x| < δ ∧ |deriv g x - deriv f x| < δ ∧
        |deriv (deriv g) x - deriv (deriv f) x| < δ) →
      HasRegularLevel g (Ioo l r) d N ∧ HasRegularLevel (deriv g) (Ioo l r) 0 M := by
  have hf' : ContDiffOn ℝ 1 (deriv f) (Ioo l r) :=
    hf.deriv_of_isOpen isOpen_Ioo (by norm_num)
  obtain ⟨a, ha, h₁⟩ := h.exists_tolerance isOpen_Ioo hf'.continuousOn
  obtain ⟨b, hb, h₂⟩ := hd.exists_tolerance isOpen_Ioo
    (hf'.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl)
  refine ⟨min a b, lt_min ha hb, fun g d hdc hg => ?_⟩
  have hi := fun x (hx : x ∈ Ioo l r) => hg x (Ioo_subset_Icc_self hx)
  exact ⟨h₁ g d (lt_min_iff.mp hdc).1
      (fun x hx => (lt_min_iff.mp (hi x hx).1).1)
      (fun x hx => (lt_min_iff.mp (hi x hx).2.1).1),
    h₂ (deriv g) 0 (by simpa using hb)
      (fun x hx => (lt_min_iff.mp (hi x hx).2.1).2)
      (fun x hx => (lt_min_iff.mp (hi x hx).2.2).2)⟩

/-- Rolle's theorem on successive gaps gives distinct critical points.
Regularity of zero for the derivative makes each of them nondegenerate. -/
theorem HasRegularLevel.rolle (h : HasRegularLevel f (Ioo l r) c (N + 1))
    (hf : ContinuousOn f (Ioo l r)) (hreg : RegularValueOn (deriv f) (Ioo l r) 0) :
    HasRegularLevel (deriv f) (Ioo l r) 0 N := by
  obtain ⟨x, hmono, hx⟩ := h
  have hgap (i : Fin N) : ∃ y ∈ Ioo (x i.castSucc) (x i.succ), deriv f y = 0 := by
    refine exists_deriv_eq_zero (hmono Fin.castSucc_lt_succ) ?_ ?_
    · exact hf.mono (Icc_subset_Ioo (hx i.castSucc).1.1 (hx i.succ).1.2)
    · exact (hx _).2.1.trans (hx _).2.1.symm
  choose y hy hdy using hgap
  refine ⟨y, ?_, fun i => ?_⟩
  · intro i j hij
    have hle : i.succ ≤ j.castSucc := Nat.succ_le_of_lt hij
    exact (hy i).2.trans_le ((hmono.monotone hle).trans (hy j).1.le)
  · have hi : y i ∈ Ioo l r :=
      ⟨(hx i.castSucc).1.1.trans (hy i).1, (hy i).2.trans (hx i.succ).1.2⟩
    exact ⟨hi, hdy i, hreg _ hi (hdy i)⟩

end Persistence

section Tilt

variable {x τ : ℝ}

theorem contDiffOn_L {n : ℕ∞ω} (hE : ContDiffOn ℝ n E s) (τ : ℝ) :
    ContDiffOn ℝ n (L E τ) s := by
  unfold L
  fun_prop

theorem deriv_L (hE : DifferentiableAt ℝ E x) (τ : ℝ) :
    deriv (L E τ) x = (1 - τ) - (1 + τ) * deriv E x := by
  simpa only [mul_one] using!
    (((hasDerivAt_id' x).const_mul (1 - τ)).sub (hE.hasDerivAt.const_mul (1 + τ))).deriv

theorem deriv_deriv_L (hE : ContDiffOn ℝ 2 E (Ioo l r)) (hx : x ∈ Ioo l r) (τ : ℝ) :
    deriv (deriv (L E τ)) x = -((1 + τ) * deriv (deriv E) x) := by
  have he : deriv (L E τ) =ᶠ[𝓝 x] fun z => (1 - τ) - (1 + τ) * deriv E z := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz
    exact deriv_L ((hE.differentiableOn (by norm_num)).differentiableAt
      (isOpen_Ioo.mem_nhds hz)) τ
  have hd : ContDiffOn ℝ 1 (deriv E) (Ioo l r) :=
    hE.deriv_of_isOpen isOpen_Ioo (by norm_num)
  rw [he.deriv_eq]
  have hdx := hd.differentiableOn_one.differentiableAt (isOpen_Ioo.mem_nhds hx)
  exact ((hdx.hasDerivAt.const_mul (1 + τ)).const_sub (1 - τ)).deriv

/-- Simple fixed points give simple zeros for all sufficiently small tilts.
Only joint continuity of the tilted derivative near these points is used. -/
theorem eventually_regular_zeros_L (hE : ContDiffOn ℝ 1 E (Ioo l r))
    {z : Fin N → ℝ} (hinj : Function.Injective z)
    (hz : ∀ i, z i ∈ Ioo l r ∧ E (z i) = z i ∧ deriv E (z i) ≠ 1) :
    ∀ᶠ τ in 𝓝 (0 : ℝ), HasRegularLevel (L E τ) (Ioo l r) 0 N := by
  have hd (u : ℝ) (hu : u ∈ Ioo l r) : DifferentiableAt ℝ E u :=
    hE.differentiableOn_one.differentiableAt (isOpen_Ioo.mem_nhds hu)
  have h0 : HasRegularLevel (L E 0) (Ioo l r) 0 N := by
    refine HasRegularLevel.of_injective hinj fun i => ?_
    obtain ⟨hi, he, hne⟩ := hz i
    refine ⟨hi, by simp [L, he], ?_⟩
    rw [deriv_L (hd _ hi)]
    simpa using sub_ne_zero.mpr hne.symm
  refine h0.eventually_of_local isOpen_Ioo (G := L E) (v := fun _ => 0)
    (fun u _ => ?_) tendsto_const_nhds ?_
  · exact (show Continuous (fun τ => L E τ u) by unfold L; fun_prop).tendsto 0
  intro u hu _ hne
  have hcont := (hE.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).continuousAt
    (isOpen_Ioo.mem_nhds hu)
  have ht : ContinuousAt (fun q : ℝ × ℝ => (1 - q.1) - (1 + q.1) * deriv E q.2) (0, u) :=
    (continuousAt_const.sub continuousAt_fst).sub
      ((continuousAt_const.add continuousAt_fst).mul
        (hcont.comp' (f := Prod.snd) (x := (0, u)) continuousAt_snd))
  rw [deriv_L (hd u hu)] at hne
  rw [← nhds_prod_eq]
  filter_upwards [ht.eventually_ne hne, continuousAt_snd.eventually
    (isOpen_Ioo.eventually_mem hu)] with q hq hqu
  rw [deriv_L (hd _ hqu)]
  exact hq

/-- Small positive tilts can meet any open condition at zero and make
`(1 - τ) / (1 + τ)` a regular value of the derivative on the whole open
domain, which may be larger than the interval containing the fixed points. -/
theorem exists_regular_tilt (hs : IsOpen s) (hE : ContDiffOn ℝ 2 E s)
    {P : ℝ → Prop} (hP : ∀ᶠ τ in 𝓝 (0 : ℝ), P τ) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ ∈ Ioo (0 : ℝ) ε, τ < 1 ∧ P τ ∧
      RegularValueOn (deriv E) s ((1 - τ) / (1 + τ)) := by
  have hd : ContDiffOn ℝ 1 (deriv E) s := hE.deriv_of_isOpen hs (by norm_num)
  have hdense : Dense {y | RegularValueOn (deriv E) s y} :=
    dense_regularValues fun _ hx =>
      hd.differentiableOn_one.differentiableAt (hs.mem_nhds hx)
  have hsmall : ∀ᶠ τ in 𝓝 (0 : ℝ), τ < ε ∧ τ < 1 ∧ P τ :=
    (gt_mem_nhds hε : ∀ᶠ τ in 𝓝 (0 : ℝ), τ < ε).and
      ((gt_mem_nhds zero_lt_one : ∀ᶠ τ in 𝓝 (0 : ℝ), τ < 1).and hP)
  obtain ⟨a, b, hab, hsub⟩ := hsmall.exists_Ioo_subset
  -- Approach 1 from below, then invert the slope parameter.
  obtain ⟨y, hy, hlo, hhi⟩ := hdense.exists_between
    (show max 0 (1 - b) < 1 from max_lt zero_lt_one (sub_lt_self _ hab.2))
  obtain ⟨hy0, hyb⟩ := max_lt_iff.mp hlo
  let τ := (1 - y) / (1 + y)
  have ht : 0 < τ := div_pos (sub_pos.mpr hhi) (by positivity)
  have htb : τ < b := by
    apply (div_lt_iff₀ (by positivity : 0 < 1 + y)).mpr
    nlinarith [mul_pos hab.2 hy0]
  obtain ⟨hte, ht1, hp⟩ := hsub (show τ ∈ Ioo a b from ⟨hab.1.trans ht, htb⟩)
  refine ⟨τ, ⟨ht, hte⟩, ht1, hp, ?_⟩
  have heq : (1 - τ) / (1 + τ) = y := by
    apply (div_eq_iff (by positivity : 1 + τ ≠ 0)).mpr
    dsimp [τ]
    field_simp
    ring
  rw [heq]
  exact hy

/-- A critical point of the tilt is precisely a preimage of the selected
slope. The second derivative there is a nonzero multiple of `E''`. -/
theorem regularValue_deriv_L (hE : ContDiffOn ℝ 2 E (Ioo l r)) (ht : 1 + τ ≠ 0)
    (hy : RegularValueOn (deriv E) (Ioo l r) ((1 - τ) / (1 + τ))) :
    RegularValueOn (deriv (L E τ)) (Ioo l r) 0 := by
  intro x hx h
  have hd := (hE.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hx)
  rw [deriv_L hd] at h
  have he : deriv E x = (1 - τ) / (1 + τ) := by
    rw [eq_div_iff ht, mul_comm]
    exact (sub_eq_zero.mp h).symm
  rw [deriv_deriv_L hE hx]
  exact neg_ne_zero.mpr (mul_ne_zero ht (hy x hx he))

/-- Arbitrarily small positive tilts preserve at least `N` simple zeros
and give at least `N - 1` nondegenerate critical points. All the counted
points are interior. In particular they are positive whenever `0 ≤ l`. -/
theorem exists_tilt (hE : ContDiffOn ℝ 2 E (Ioo l r)) (hN : 2 ≤ N)
    {z : Fin N → ℝ} (hinj : Function.Injective z)
    (hz : ∀ i, z i ∈ Ioo l r ∧ E (z i) = z i ∧ deriv E (z i) ≠ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ τ ∈ Ioo (0 : ℝ) ε, τ < 1 ∧
      RegularValueOn (deriv E) (Ioo l r) ((1 - τ) / (1 + τ)) ∧
      RegularValueOn (deriv (L E τ)) (Ioo l r) 0 ∧
      HasRegularLevel (L E τ) (Ioo l r) 0 N ∧
      HasRegularLevel (deriv (L E τ)) (Ioo l r) 0 (N - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
  have hzero := eventually_regular_zeros_L (hE.of_le (by norm_num)) hinj hz
  obtain ⟨τ, ht, ht1, hτ, hy⟩ := exists_regular_tilt isOpen_Ioo hE hzero hε
  have hreg := regularValue_deriv_L hE (ne_of_gt (add_pos zero_lt_one ht.1)) hy
  exact ⟨τ, ht, ht1, hy, hreg, hτ, hτ.rolle (contDiffOn_L hE τ).continuousOn hreg⟩

/-- Compact-interval form for approximation of a tilt. Once the tilt is
fixed, every function within the stated C² tolerance has the two families
of positive interior points. The tilt itself satisfies the bound. -/
theorem exists_stable_tilt (hE : ContDiffOn ℝ 2 E (Icc l r)) (hl : 0 ≤ l) (hN : 2 ≤ N)
    {z : Fin N → ℝ} (hinj : Function.Injective z)
    (hz : ∀ i, z i ∈ Ioo l r ∧ E (z i) = z i ∧ deriv E (z i) ≠ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ τ ∈ Ioo (0 : ℝ) ε, τ < 1 ∧
      RegularValueOn (deriv E) (Ioo l r) ((1 - τ) / (1 + τ)) ∧
      RegularValueOn (deriv (L E τ)) (Ioo l r) 0 ∧
      ∃ δ > 0, ∀ g : ℝ → ℝ,
        (∀ x ∈ Icc l r, |g x - L E τ x| < δ ∧ |deriv g x - deriv (L E τ) x| < δ ∧
          |deriv (deriv g) x - deriv (deriv (L E τ)) x| < δ) →
        (∃ u : Fin N → ℝ, StrictMono u ∧
          ∀ i, u i ∈ Ioo l r ∧ 0 < u i ∧ g (u i) = 0 ∧ deriv g (u i) ≠ 0) ∧
        (∃ v : Fin (N - 1) → ℝ, StrictMono v ∧
          ∀ i, v i ∈ Ioo l r ∧ 0 < v i ∧ deriv g (v i) = 0 ∧
            deriv (deriv g) (v i) ≠ 0) := by
  have hinner := hE.mono Ioo_subset_Icc_self
  obtain ⟨τ, ht, ht1, hy, hreg, hzero, hcrit⟩ := exists_tilt hinner hN hinj hz hε
  obtain ⟨δ, hδ, hstable⟩ :=
    exists_tolerance_of_contDiffOn (contDiffOn_L hinner τ) hzero hcrit
  refine ⟨τ, ht, ht1, hy, hreg, δ, hδ, fun g hg => ?_⟩
  obtain ⟨hu, hv⟩ := hstable g 0 (by simpa using hδ) hg
  exact ⟨hu.positive hl, hv.positive hl⟩

end Tilt

end Periodic.Tilt
