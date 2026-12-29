-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs

@[expose] public section
noncomputable section

open Real Set Filter Topology

namespace Periodic.Shift

/-!
# A common perturbation of finitely many real zeros

Each side of each old zero gives one interval on which one sign of the
parameter forces a root. Counting these intervals before choosing the
parameter gives a single sign that works for all sufficiently small shifts.
-/

variable {f : Scalar} {c : ℝ} {N : ℕ}

/-- Data at one old zero. Endpoints can be chosen arbitrarily close on
either side. The allowed parameter neighborhood for continuity in the
space variable may depend on the endpoint. -/
structure LocalData (f : Scalar) (c : ℝ) : Prop where
  root : f 0 c = 0
  positive : 0 < deriv (fun t => f t c) 0
  left : ∃ᶠ e in 𝓝[<] c, f 0 e ≠ 0 ∧ ContinuousAt (fun t => f t e) 0
  right : ∃ᶠ e in 𝓝[>] c, f 0 e ≠ 0 ∧ ContinuousAt (fun t => f t e) 0
  continuous : ∀ᶠ e in 𝓝 c, ∀ᶠ t in 𝓝 (0 : ℝ), ContinuousOn (f t) (uIcc c e)

/-- All nearby zeros off the unperturbed parameter are simple in the space variable. -/
def RegularNear (f : Scalar) (c : ℝ) : Prop :=
  ∀ᶠ z : Plane in 𝓝 (0, c), z.1 ≠ 0 → f z.1 z.2 = 0 → deriv (f z.1) z.2 ≠ 0

/-- The positive parameter derivative determines the sign at the old zero. -/
theorem LocalData.sign (h : LocalData f c) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), (0 < f t c ∧ 0 < t) ∨ (f t c < 0 ∧ t < 0) := by
  have hd := (differentiableAt_of_deriv_ne_zero h.positive.ne').hasDerivAt
  have hs := hasDerivAt_iff_tendsto_slope.mp hd
  filter_upwards [hs.eventually (eventually_gt_nhds h.positive)] with t ht
  simp only [slope_def_field, h.root, sub_zero] at ht
  exact div_pos_iff.mp ht

private theorem eventually_interval {s : Set ℝ} (hs : s ∈ 𝓝 c) :
    ∀ᶠ e in 𝓝 c, uIcc c e ⊆ s := by
  obtain ⟨a, b, hc, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp hs
  filter_upwards [Ioo_mem_nhds hc.1 hc.2] with e he
  exact (ordConnected_Ioo.uIcc_subset hc he).trans hab

private def OnSide (b : Bool) (c y : ℝ) : Prop := if b then c < y else y < c

private theorem OnSide.of_mem {e y : ℝ} {b : Bool} (he : OnSide b c e)
    (hy : y ∈ uIcc c e) (hne : y ≠ c) : OnSide b c y := by
  cases b <;> simp only [OnSide, Bool.false_eq_true, ↓reduceIte] at he ⊢
  · rw [uIcc_of_ge he.le] at hy
    exact lt_of_le_of_ne hy.2 hne
  · rw [uIcc_of_le he.le] at hy
    exact lt_of_le_of_ne hy.1 hne.symm

/-- One endpoint determines a sign. The extra predicate allows the
interval to be restricted to any prescribed neighborhood and carries
local properties of the perturbed zeros through the argument. -/
private theorem LocalData.halfInterval (h : LocalData f c) (b : Bool)
    {P : ℝ → ℝ → Prop}
    (hp : ∀ᶠ z : Plane in 𝓝 (0, c), z.1 ≠ 0 → f z.1 z.2 = 0 → P z.1 z.2) :
    ∃ q : Prop, ∀ᶠ t in 𝓝[≠] (0 : ℝ), (q ↔ 0 < t) →
      ∃ y, OnSide b c y ∧ f t y = 0 ∧ P t y := by
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp hp
  have hclose := h.continuous.and (eventually_interval hv)
  have hend : ∃ e, (f 0 e ≠ 0 ∧ ContinuousAt (fun t => f t e) 0) ∧
      OnSide b c e ∧ (∀ᶠ t in 𝓝 (0 : ℝ), ContinuousOn (f t) (uIcc c e)) ∧
      uIcc c e ⊆ v := by
    cases b
    · exact (h.left.and_eventually
        (eventually_mem_nhdsWithin.and (hclose.filter_mono nhdsWithin_le_nhds))).exists
    · exact (h.right.and_eventually
        (eventually_mem_nhdsWithin.and (hclose.filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨e, ⟨hne, he⟩, hb, hcont, hsub⟩ := hend
  refine ⟨f 0 e < 0, ?_⟩
  have hstable : ∀ᶠ t in 𝓝 (0 : ℝ), (f 0 e < 0 → f t e < 0) ∧ (0 < f 0 e → 0 < f t e) := by
    rcases hne.lt_or_gt with hneg | hpos
    · filter_upwards [he.eventually (eventually_lt_nhds hneg)] with t ht
      exact ⟨fun _ => ht, fun h' => (hneg.not_gt h').elim⟩
    · filter_upwards [he.eventually (eventually_gt_nhds hpos)] with t ht
      exact ⟨fun h' => (hpos.not_gt h').elim, fun _ => ht⟩
  filter_upwards [h.sign, hstable.filter_mono nhdsWithin_le_nhds,
    hcont.filter_mono nhdsWithin_le_nhds, mem_nhdsWithin_of_mem_nhds hu] with t hs ht hc htu
  intro hsign
  have hcross : 0 ∈ uIcc (f t c) (f t e) := by
    rw [mem_uIcc]
    rcases hs with ⟨hfc, hpos⟩ | ⟨hfc, hneg⟩
    · exact Or.inr ⟨(ht.1 (hsign.mpr hpos)).le, hfc.le⟩
    · have hpos := lt_of_le_of_ne (le_of_not_gt (hsign.not.mpr hneg.not_gt)) hne.symm
      exact Or.inl ⟨hfc.le, (ht.2 hpos).le⟩
  obtain ⟨y, hy, hfy⟩ := intermediate_value_uIcc hc hcross
  have ht0 : t ≠ 0 := hs.elim (fun s => s.2.ne') (fun s => s.2.ne)
  have hfc : f t c ≠ 0 := hs.elim (fun s => s.1.ne') (fun s => s.1.ne)
  exact ⟨y, hb.of_mem hy (fun h => hfc (h ▸ hfy)), hfy, huv (a := (t, y)) ⟨htu, hsub hy⟩ ht0 hfy⟩

/-- Strict comparison with all other centers gives pairwise disjoint
neighborhoods without having to choose a minimum separation. -/
private def Closest (x : Fin N → ℝ) (i : Fin N) (y : ℝ) : Prop :=
  ∀ j, i ≠ j → dist y (x i) < dist y (x j)

private theorem eventually_closest {x : Fin N → ℝ} (hx : Function.Injective x) (i : Fin N) :
    ∀ᶠ y in 𝓝 (x i), Closest x i y := by
  unfold Closest
  apply eventually_all.mpr
  intro j
  by_cases hij : i = j
  · exact Eventually.of_forall fun _ h => (h hij).elim
  have hlt : dist (x i) (x i) < dist (x i) (x j) := by
    rw [dist_self]
    exact dist_pos.mpr (hx.ne hij)
  filter_upwards [(continuousAt_id.dist continuousAt_const).eventually_lt
    (continuousAt_id.dist continuousAt_const) hlt] with y hy
  exact fun _ => hy

private theorem same_halfInterval {x : Fin N → ℝ} {a b : Fin N × Bool} {y : ℝ}
    (ha : OnSide a.2 (x a.1) y) (hb : OnSide b.2 (x b.1) y)
    (hca : Closest x a.1 y) (hcb : Closest x b.1 y) : a = b := by
  have h : a.1 = b.1 := by
    by_contra hne
    exact (hca _ hne).not_gt (hcb _ (Ne.symm hne))
  refine Prod.ext h ?_
  rw [h] at ha
  cases ea : a.2 <;> cases eb : b.2 <;> simp [OnSide, ea, eb] at ha hb ⊢
  · exact ha.not_gt hb
  · exact ha.not_gt hb

/-- Of two classes partitioning the two sides of each center, at least
one admits an injection of the original index type. -/
private theorem majority (q : Fin N × Bool → Prop) :
    (∃ e : Fin N ↪ Fin N × Bool, ∀ i, q (e i)) ∨
    (∃ e : Fin N ↪ Fin N × Bool, ∀ i, ¬q (e i)) := by
  classical
  have embed (p : Fin N × Bool → Prop) (h : N ≤ Fintype.card {j // p j}) :
      ∃ e : Fin N ↪ Fin N × Bool, ∀ i, p (e i) := by
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin N) ≤ Fintype.card {j // p j} by simpa using h)
    exact ⟨⟨fun i => (e i).val, fun _ _ he => e.injective (Subtype.ext he)⟩, fun i => (e i).property⟩
  by_cases h : N ≤ Fintype.card {j // q j}
  · exact Or.inl (embed q h)
  · right
    apply embed (fun j => ¬q j)
    rw [Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega

/-- At least `N` distinct roots with the indicated additional property. -/
def HasRoots (f : Scalar) (N : ℕ) (P : ℝ → ℝ → Prop) (t : ℝ) : Prop :=
  ∃ y : Fin N → ℝ, Function.Injective y ∧ ∀ i, f t (y i) = 0 ∧ P t (y i)

/-- A single side of zero works for every sufficiently small parameter on
that side. Any property of nearby perturbed roots can be retained. -/
theorem eventually_many_roots {x : Fin N → ℝ} (hx : Function.Injective x)
    (h : ∀ i, LocalData f (x i)) {P : ℝ → ℝ → Prop}
    (hp : ∀ i, ∀ᶠ z : Plane in 𝓝 (0, x i), z.1 ≠ 0 → f z.1 z.2 = 0 → P z.1 z.2) :
    (∀ᶠ t in 𝓝[>] (0 : ℝ), HasRoots f N P t) ∨
    (∀ᶠ t in 𝓝[<] (0 : ℝ), HasRoots f N P t) := by
  have half (j : Fin N × Bool) :
      ∃ q : Prop, ∀ᶠ t in 𝓝[≠] (0 : ℝ), (q ↔ 0 < t) →
        ∃ y, OnSide j.2 (x j.1) y ∧ f t y = 0 ∧ Closest x j.1 y ∧ P t y := by
    apply (h j.1).halfInterval j.2 (P := fun t y => Closest x j.1 y ∧ P t y)
    filter_upwards [hp j.1, (eventually_closest hx j.1).prod_inr_nhds (0 : ℝ)] with z hz hc
    exact fun ht hf => ⟨hc, hz ht hf⟩
  choose q hq using half
  have collect : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ e : Fin N ↪ Fin N × Bool,
      (∀ i, q (e i) ↔ 0 < t) → HasRoots f N P t := by
    filter_upwards [eventually_all.mpr hq] with t ht
    intro e he
    choose y hside hroot hnear hprop using fun i => ht (e i) (he i)
    refine ⟨y, ?_, fun i => ⟨hroot i, hprop i⟩⟩
    intro i k hik
    exact e.injective (same_halfInterval (a := e i) (b := e k) (hside i)
      (hik.symm ▸ hside k) (hnear i) (hik.symm ▸ hnear k))
  rcases majority q with ⟨e, he⟩ | ⟨e, he⟩
  · left
    filter_upwards [collect.filter_mono (nhdsGT_le_nhdsNE 0),
      eventually_mem_nhdsWithin] with t ht hpos
    exact ht e (fun i => iff_of_true (he i) hpos)
  · right
    filter_upwards [collect.filter_mono (nhdsLT_le_nhdsNE 0),
      eventually_mem_nhdsWithin] with t ht hneg
    exact ht e (fun i => iff_of_false (he i) (show t < 0 from hneg).not_gt)

/-- Arbitrarily small common nonzero shifts, with a local condition on
the roots. In particular the condition may prescribe their location. -/
theorem exists_shift_with {x : Fin N → ℝ} (hx : Function.Injective x)
    (h : ∀ i, LocalData f (x i)) {P : ℝ → ℝ → Prop}
    (hp : ∀ i, ∀ᶠ z : Plane in 𝓝 (0, x i), z.1 ≠ 0 → f z.1 z.2 = 0 → P z.1 z.2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, t ≠ 0 ∧ |t| < ε ∧ HasRoots f N P t := by
  rcases eventually_many_roots hx h hp with hr | hr
  · obtain ⟨t, ht, hpos, hlt⟩ := (hr.and (eventually_mem_set.mpr (Ioo_mem_nhdsGT hε))).exists
    exact ⟨t, hpos.ne', by rwa [abs_of_pos hpos], ht⟩
  · obtain ⟨t, ht, hlt, hneg⟩ :=
      (hr.and (eventually_mem_set.mpr (Ioo_mem_nhdsLT (neg_lt_zero.mpr hε)))).exists
    exact ⟨t, hneg.ne, by rwa [abs_of_neg hneg, neg_lt], ht⟩

/-- The count alone requires no regularity assumption on perturbed zeros. -/
theorem exists_shift {x : Fin N → ℝ} (hx : Function.Injective x)
    (h : ∀ i, LocalData f (x i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, t ≠ 0 ∧ |t| < ε ∧
      ∃ y : Fin N → ℝ, Function.Injective y ∧ ∀ i, f t (y i) = 0 := by
  obtain ⟨t, ht, hlt, y, hy, hfy⟩ := exists_shift_with hx h (P := fun _ _ => True)
    (fun _ => Eventually.of_forall fun _ _ _ => trivial) hε
  exact ⟨t, ht, hlt, y, hy, fun i => (hfy i).1⟩

/-- The same shift gives simple roots when nearby perturbed zeros are regular. -/
theorem exists_simple_shift {x : Fin N → ℝ} (hx : Function.Injective x)
    (h : ∀ i, LocalData f (x i)) (hreg : ∀ i, RegularNear f (x i))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, t ≠ 0 ∧ |t| < ε ∧ ∃ y : Fin N → ℝ, Function.Injective y ∧
      ∀ i, f t (y i) = 0 ∧ deriv (f t) (y i) ≠ 0 :=
  exists_shift_with hx h (P := fun t y => deriv (f t) y ≠ 0) hreg hε

section Analytic

variable {g : ℝ → ℝ}

/-- Near a point of a real analytic graph, every sufficiently close
point of *different height* is regular. If the derivative vanishes
locally, the graph is horizontal and there are no such points. -/
theorem eventually_deriv_ne_of_value_ne (hg : AnalyticAt ℝ g c) :
    ∀ᶠ y in 𝓝 c, g y ≠ g c → deriv g y ≠ 0 := by
  rcases hg.deriv.eventually_eq_zero_or_eventually_ne_zero with hz | hn
  · obtain ⟨a, b, hc, hab⟩ :=
      mem_nhds_iff_exists_Ioo_subset.mp (hz.and hg.eventually_analyticAt)
    have hdiff : DifferentiableOn ℝ g (Ioo a b) :=
      fun _ hy => (hab hy).2.differentiableAt.differentiableWithinAt
    have hzero : EqOn (deriv g) 0 (Ioo a b) := fun _ hy => (hab hy).1
    filter_upwards [Ioo_mem_nhds hc.1 hc.2] with y hy
    exact fun hne => (hne (isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      hdiff hzero hy hc)).elim
  · filter_upwards [eventually_nhdsWithin_iff.mp hn] with y hy
    exact fun hne => hy (show y ≠ c from fun h => hne (congrArg g h))

private theorem parameter_deriv {t y : ℝ}
    (hd : DifferentiableAt ℝ (Function.uncurry f) (t, y)) :
    deriv (fun s => f s y) t = fderiv ℝ (Function.uncurry f) (t, y) (1, 0) :=
  (hd.hasFDerivAt.comp_hasDerivAt (f := fun s => (s, y)) t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t y))).deriv

/-- Differentiation of the identity along the zero graph relates the two
partial derivatives, with the parameter in the first slot. -/
theorem deriv_on_graph {y : ℝ} (hg : DifferentiableAt ℝ g y)
    (hd : DifferentiableAt ℝ (Function.uncurry f) (g y, y))
    (hz : ∀ᶠ u in 𝓝 y, f (g u) u = 0) :
    deriv (f (g y)) y = -(deriv g y * deriv (fun t => f t y) (g y)) := by
  let D := fderiv ℝ (Function.uncurry f) (g y, y)
  have hx : deriv (f (g y)) y = D (0, 1) :=
    (hd.hasFDerivAt.comp_hasDerivAt y ((hasDerivAt_const y (g y)).prodMk (hasDerivAt_id' y))).deriv
  have hcomp : HasDerivAt (fun u => f (g u) u) (D (deriv g y, 1)) y :=
    hd.hasFDerivAt.comp_hasDerivAt (f := fun u => (g u, u)) y
      (hg.hasDerivAt.prodMk (hasDerivAt_id' y))
  have hz' : D (deriv g y, 1) = 0 :=
    hcomp.unique ((hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hz)
  rw [show (deriv g y, (1 : ℝ)) = (0, 1) + deriv g y • ((1, 0) : Plane) by
    ext <;> simp, map_add, map_smul, smul_eq_mul] at hz'
  rw [hx, parameter_deriv hd]
  exact eq_neg_of_add_eq_zero_left hz'

/-- An analytic zero graph gives regularity at nonzero shifts. Joint
differentiability and the nonvanishing parameter derivative are needed
only on the graph. Isolation of the original zero is not needed here. -/
theorem regularNear_of_analytic_graph (hg : AnalyticAt ℝ g c) (hg0 : g c = 0)
    (hgraph : ∀ᶠ z : Plane in 𝓝 (0, c), f z.1 z.2 = 0 ↔ z.1 = g z.2)
    (hd : ∀ᶠ y in 𝓝 c, DifferentiableAt ℝ (Function.uncurry f) (g y, y))
    (hp : ∀ᶠ y in 𝓝 c, deriv (fun t => f t y) (g y) ≠ 0) :
    RegularNear f c := by
  have hlim : Tendsto (fun y => (g y, y)) (𝓝 c) (𝓝 (0, c)) := by
    simpa only [hg0, id_eq] using (hg.continuousAt.prodMk continuousAt_id).tendsto
  have hz : ∀ᶠ y in 𝓝 c, f (g y) y = 0 := by
    filter_upwards [hlim.eventually hgraph] with y hy
    exact hy.mpr rfl
  have hsimple : ∀ᶠ y in 𝓝 c, g y ≠ 0 → deriv (f (g y)) y ≠ 0 := by
    filter_upwards [hg.eventually_analyticAt, hd, hp, hz.eventually_nhds,
      eventually_deriv_ne_of_value_ne hg] with y hy hd' hp' hz' hne
    intro hgy
    rw [deriv_on_graph hy.differentiableAt hd' hz']
    exact neg_ne_zero.mpr (mul_ne_zero (hne (hg0.symm ▸ hgy)) hp')
  unfold RegularNear
  filter_upwards [hgraph, hsimple.prod_inr_nhds (0 : ℝ)] with z hzg hs
  intro ht hroot
  rw [hzg.mp hroot] at ht ⊢
  exact hs ht

/-- The analytic inverse theorem at a fixed point of a plane map.
Injectivity of the differential suffices in equal finite dimensions. -/
private theorem analytic_inverse {F : Plane → Plane} {a : Plane}
    (ha : AnalyticAt ℝ F a) (hfix : F a = a)
    (hker : ∀ v, fderiv ℝ F a v = 0 → v = 0) :
    ∃ H : Plane → Plane, AnalyticAt ℝ H a ∧ H a = a ∧
      (∀ᶠ z in 𝓝 a, H (F z) = z) ∧ (∀ᶠ z in 𝓝 a, F (H z) = z) := by
  let L := (fderiv ℝ F a).toLinearMap
  have hinj : Function.Injective L := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr hker)
  let A := (LinearEquiv.ofInjectiveEndo L hinj).toContinuousLinearEquiv
  have hd : HasStrictFDerivAt F (A : Plane →L[ℝ] Plane) a := ha.hasStrictFDerivAt
  let H := hd.localInverse F A a
  have hH : AnalyticAt ℝ H (F a) :=
    (hd.toOpenPartialHomeomorph F).analyticAt_symm' (i := A)
      hd.mem_toOpenPartialHomeomorph_source ha rfl
  have hleft : H (F a) = a := hd.localInverse_apply_image
  have hright : ∀ᶠ z in 𝓝 (F a), F (H z) = z := hd.eventually_right_inverse
  rw [hfix] at hH hleft hright
  exact ⟨H, hH, hleft, hd.eventually_left_inverse, hright⟩

/-- The zero set is locally an analytic graph over the space variable.
Invert the map sending `(t,y)` to `(f t y,y)` and restrict its inverse
to the vertical line through the old zero. -/
theorem exists_analytic_graph (ha : AnalyticAt ℝ (Function.uncurry f) (0, c))
    (h0 : f 0 c = 0) (hp : deriv (fun t => f t c) 0 ≠ 0) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g c ∧ g c = 0 ∧
      ∀ᶠ z : Plane in 𝓝 (0, c), f z.1 z.2 = 0 ↔ z.1 = g z.2 := by
  let F : Plane → Plane := fun z => (f z.1 z.2, z.2)
  have hF : AnalyticAt ℝ F (0, c) := ha.prod analyticAt_snd
  have hfix : F (0, c) = (0, c) := Prod.ext h0 rfl
  have hker : ∀ v, fderiv ℝ F (0, c) v = 0 → v = 0 := by
    have hD : fderiv ℝ F (0, c) =
        (fderiv ℝ (Function.uncurry f) (0, c)).prod (ContinuousLinearMap.snd ℝ ℝ ℝ) :=
      (ha.differentiableAt.hasFDerivAt.prodMk hasFDerivAt_snd).fderiv
    rintro ⟨t, y⟩ h
    rw [hD] at h
    have hy : y = 0 := congrArg Prod.snd h
    subst y
    have ht : fderiv ℝ (Function.uncurry f) (0, c) (t, 0) = 0 := congrArg Prod.fst h
    rw [show (t, (0 : ℝ)) = t • ((1, 0) : Plane) by ext <;> simp,
      map_smul, smul_eq_mul, ← parameter_deriv ha.differentiableAt] at ht
    exact Prod.ext ((mul_eq_zero.mp ht).resolve_right hp) rfl
  obtain ⟨H, hH, hH0, hleft, hright⟩ := analytic_inverse hF hfix hker
  let g : ℝ → ℝ := fun y => (H (0, y)).1
  have hg : AnalyticAt ℝ g c := analyticAt_fst.comp hH.along_snd
  refine ⟨g, hg, congrArg Prod.fst hH0, ?_⟩
  have hlim : Tendsto (fun z : Plane => ((0 : ℝ), z.2)) (𝓝 (0, c)) (𝓝 (0, c)) :=
    (continuousAt_const.prodMk continuousAt_snd).tendsto
  filter_upwards [hleft, hlim.eventually hright] with z hl hr
  constructor
  · intro hz
    have heq : F z = (0, z.2) := Prod.ext hz rfl
    rw [heq] at hl
    exact congrArg Prod.fst hl.symm
  · intro hz
    have hs := congrArg Prod.snd hr
    have heq : H (0, z.2) = z := Prod.ext hz.symm hs
    rw [heq] at hr
    exact congrArg Prod.fst hr

/-- Joint analyticity and parameter transversality suffice for simplicity
of every nearby root at a nonzero parameter. -/
theorem regularNear_of_analytic (ha : AnalyticAt ℝ (Function.uncurry f) (0, c))
    (h0 : f 0 c = 0) (hp : deriv (fun t => f t c) 0 ≠ 0) :
    RegularNear f c := by
  obtain ⟨g, hg, hg0, hgraph⟩ := exists_analytic_graph ha h0 hp
  have hlim : Tendsto (fun y => (g y, y)) (𝓝 c) (𝓝 (0, c)) := by
    simpa only [hg0, id_eq] using (hg.continuousAt.prodMk continuousAt_id).tendsto
  have hd : ∀ᶠ y in 𝓝 c, DifferentiableAt ℝ (Function.uncurry f) (g y, y) :=
    (hlim.eventually ha.eventually_analyticAt).mono fun _ h => h.differentiableAt
  refine regularNear_of_analytic_graph hg hg0 hgraph hd ?_
  have hc : ContinuousAt (fun z => fderiv ℝ (Function.uncurry f) z (1, 0)) (0, c) :=
    ha.fderiv.continuousAt.clm_apply continuousAt_const
  rw [parameter_deriv ha.differentiableAt] at hp
  filter_upwards [hd, hlim.eventually (hc.eventually_ne hp)] with y hy hne
  rwa [parameter_deriv hy]

end Analytic

/-- Joint continuity on a neighborhood supplies the interval and endpoint
continuity conditions at an isolated zero. -/
theorem LocalData.of_continuous (hc : ∀ᶠ z : Plane in 𝓝 (0, c), ContinuousAt (Function.uncurry f) z)
    (h0 : f 0 c = 0) (hiso : ∀ᶠ y in 𝓝[≠] c, f 0 y ≠ 0)
    (hp : 0 < deriv (fun t => f t c) 0) : LocalData f c := by
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp hc
  have hend : ∀ᶠ e in 𝓝[≠] c, f 0 e ≠ 0 ∧ ContinuousAt (fun t => f t e) 0 := by
    filter_upwards [hiso, mem_nhdsWithin_of_mem_nhds hv] with e he hev
    have hce : ContinuousAt (Function.uncurry f) (0, e) := huv ⟨mem_of_mem_nhds hu, hev⟩
    exact ⟨he, hce.comp (f := fun t => (t, e)) (continuousAt_id.prodMk continuousAt_const)⟩
  refine ⟨h0, hp, (hend.filter_mono (nhdsLT_le_nhdsNE c)).frequently,
    (hend.filter_mono (nhdsGT_le_nhdsNE c)).frequently, ?_⟩
  filter_upwards [eventually_interval hv] with e he
  filter_upwards [hu] with t ht
  intro y hy
  have hcy : ContinuousAt (Function.uncurry f) (t, y) := huv ⟨ht, he hy⟩
  exact (hcy.comp (f := fun s => (t, s))
    (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

/-- A common arbitrarily small shift giving at least `N` distinct simple
zeros from isolated zeros of an analytic displacement. Only germs at
the selected points are required. -/
theorem exists_simple_shift_of_analytic {x : Fin N → ℝ} (hx : Function.Injective x)
    (ha : ∀ i, AnalyticAt ℝ (Function.uncurry f) (0, x i))
    (h0 : ∀ i, f 0 (x i) = 0)
    (hiso : ∀ i, ∀ᶠ y in 𝓝[≠] (x i), f 0 y ≠ 0)
    (hp : ∀ i, 0 < deriv (fun t => f t (x i)) 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, t ≠ 0 ∧ |t| < ε ∧ ∃ y : Fin N → ℝ, Function.Injective y ∧
      ∀ i, f t (y i) = 0 ∧ deriv (f t) (y i) ≠ 0 := by
  refine exists_simple_shift hx (fun i => ?_) (fun i =>
    regularNear_of_analytic (ha i) (h0 i) (hp i).ne') hε
  exact LocalData.of_continuous
    ((ha i).eventually_analyticAt.mono fun _ h => h.continuousAt) (h0 i) (hiso i) (hp i)

end Periodic.Shift
