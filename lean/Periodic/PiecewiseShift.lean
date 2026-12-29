-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
public import Periodic.Perturb
public import Periodic.Polygon
@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Periodic.PiecewiseShift

open Periodic.Polygon

/-- Analytic dependence for one scalar initial value problem with additive forcing.
The reference solution only needs analyticity of the field along its graph.
Nearby solutions stay in the given open set throughout the closed interval.
The last inequality is the positive first variation in the forcing parameter. -/
def AnalyticLegIVP : Prop :=
  ∀ (Ω : Set Plane) (f : Scalar) (a b : ℝ) (u : ℝ → ℝ),
    IsOpen Ω → a < b → Solves f a b u →
    (∀ t ∈ Icc a b, (t, u t) ∈ Ω) →
    (∀ t ∈ Icc a b, AnalyticAt ℝ (Function.uncurry f) (t, u t)) →
    ∃ E : Plane → ℝ, E (0, u a) = u b ∧ AnalyticAt ℝ E (0, u a) ∧
      (∀ᶠ z : Plane in 𝓝 (0, u a), ∃ w : ℝ → ℝ, w a = z.2 ∧ w b = E z ∧
        (∀ t ∈ Icc a b, (t, w t) ∈ Ω) ∧ Solves (fun t y => f t y + z.1) a b w) ∧
      0 < deriv (fun s => E (s, u a)) 0

variable {k p b N : ℕ}

/-- Initial and terminal values joined by a solution of the successive equations. -/
def Relation (P B : Fin k → Scalar) (x y : ℝ) : Prop :=
  ∃ (v : ℕ → ℝ) (u : Fin k → ℝ → ℝ), v 0 = x ∧ v k = y ∧
    ∀ i : Fin k, u i 0 = v i.val ∧ u i 1 = v (i.val + 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, B i t (u i t) ≠ 0) ∧
      Solves (fun t z => P i t z / B i t z) 0 1 (u i)

/-- A fixed point with a local return map whose displacement has a simple zero. -/
def SimpleClosed (P B : Fin k → Scalar) (x : ℝ) : Prop :=
  Relation P B x x ∧ ∃ R : ℝ → ℝ, R x = x ∧
    (∀ᶠ z in 𝓝 x, Relation P B z (R z)) ∧ deriv (fun z => R z - z) x ≠ 0

variable {P B : Fin k → Scalar} {x y : ℝ}

theorem relation_self : Relation P B x x ↔ PiecewiseClosed P B x := Iff.rfl

/-- Equivalently, the return map itself is differentiable with multiplier
different from one. The relation at the fixed point follows by specialization. -/
theorem simpleClosed_iff_hasDerivAt :
    SimpleClosed P B x ↔ ∃ R : ℝ → ℝ, R x = x ∧
      (∀ᶠ z in 𝓝 x, Relation P B z (R z)) ∧ ∃ m : ℝ, HasDerivAt R m x ∧ m ≠ 1 := by
  constructor
  · rintro ⟨_, R, he, hv, hd⟩
    have h := (differentiableAt_of_deriv_ne_zero hd).hasDerivAt.add (hasDerivAt_id' x)
    refine ⟨R, he, hv, deriv (fun z => R z - z) x + 1, ?_, ?_⟩
    · simpa only [Pi.add_def, sub_add_cancel] using h
    · exact fun heq => hd (add_right_cancel (heq.trans (zero_add _).symm))
  · rintro ⟨R, he, hv, m, hm, hne⟩
    refine ⟨by simpa only [he] using hv.self_of_nhds, R, he, hv, ?_⟩
    exact (hm.sub (hasDerivAt_id' x)).deriv.trans_ne (sub_ne_zero.mpr hne)

private def Leg (A D : Scalar) (x y : ℝ) : Prop :=
  ∃ u : ℝ → ℝ, u 0 = x ∧ u 1 = y ∧ (∀ t ∈ Icc (0 : ℝ) 1, D t (u t) ≠ 0) ∧
    Solves (fun t z => A t z / D t z) 0 1 u

/-- Taking the open set where the denominator is nonzero keeps both endpoint
tests, even when consecutive legs have different denominators. -/
private theorem analytic_leg (flow : AnalyticLegIVP) {A D : Scalar}
    (hA : Deg k p A) (hD : Deg k b D) (h : Leg A D x y) :
    ∃ E : Plane → ℝ, E (0, x) = y ∧ AnalyticAt ℝ E (0, x) ∧
      (∀ᶠ z : Plane in 𝓝 (0, x), Leg (fun t r => A t r + z.1 * D t r) D z.2 (E z)) ∧
      0 < deriv (fun s => E (s, x)) 0 := by
  obtain ⟨u, rfl, rfl, hne, hu⟩ := h
  let Ω : Set Plane := {z | D z.1 z.2 ≠ 0}
  have hc : Continuous (Function.uncurry D) := continuous_iff_continuousAt.mpr
    fun z => (hD.analytic z).continuousAt
  have ho : IsOpen Ω := isOpen_ne_fun hc continuous_const
  obtain ⟨E, he, ha, hv, hp⟩ := flow Ω (fun t r => A t r / D t r) 0 1 u
    ho zero_lt_one hu hne (fun t ht => (hA.analytic _).div (hD.analytic _) (hne t ht))
  refine ⟨E, he, ha, ?_, hp⟩
  filter_upwards [hv] with z hz
  obtain ⟨w, hw, hw', hΩ, hs⟩ := hz
  refine ⟨w, hw, hw', hΩ, fun t ht => ?_⟩
  simp only [add_div, mul_div_cancel_right₀ _ (show D t (w t) ≠ 0 from hΩ t ht)]
  exact hs t ht

/-- A chain of the first n legs, with the intermediate endpoint data retained. -/
private def Prefix (P B : Fin k → Scalar) (n : ℕ) (x y : ℝ) : Prop :=
  ∃ v : ℕ → ℝ, v 0 = x ∧ v n = y ∧
    ∀ i : Fin k, i.val < n → Leg (P i) (B i) (v i.val) (v (i.val + 1))

private theorem Prefix.snoc {i : Fin k} {r : ℝ} (h : Prefix P B i.val x y)
    (hl : Leg (P i) (B i) y r) : Prefix P B (i.val + 1) x r := by
  obtain ⟨v, h0, he, hv⟩ := h
  refine ⟨Function.update v (i.val + 1) r, by simp [h0], by simp, ?_⟩
  intro j hj
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hji | hji
  · have h₁ : j.val ≠ i.val + 1 := by omega
    have h₂ : j.val + 1 ≠ i.val + 1 := by omega
    rw [Function.update_of_ne h₁, Function.update_of_ne h₂]
    exact hv j hji
  · have : j = i := Fin.ext hji
    subst j
    simpa [he] using hl

private theorem Prefix.relation (h : Prefix P B k x y) : Relation P B x y := by
  obtain ⟨v, h0, he, hv⟩ := h
  choose u hu using fun i => hv i i.isLt
  exact ⟨v, u, h0, he, hu⟩

/-- Until the last leg, the terminal map is independent of the parameter.
At each step we restrict to the inverse image of the next initial neighborhood. -/
private theorem analytic_prefix (flow : AnalyticLegIVP)
    (hP : ∀ i, Deg k p (P i)) (hB : ∀ i, Deg k b (B i))
    {v : ℕ → ℝ} (h : ∀ i : Fin k, Leg (P i) (B i) (v i.val) (v (i.val + 1)))
    (n : ℕ) (hn : n < k) :
    ∃ F : ℝ → ℝ, F (v 0) = v n ∧ AnalyticAt ℝ F (v 0) ∧
      ∀ᶠ y in 𝓝 (v 0), ∀ a : ℝ, Prefix (perturbLast P B a) B n y (F y) := by
  induction n with
  | zero =>
    refine ⟨id, rfl, analyticAt_id, Eventually.of_forall fun y a => ?_⟩
    exact ⟨fun _ => y, rfl, rfl, fun i hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ n ih =>
    let i : Fin k := ⟨n, Nat.lt_of_succ_lt hn⟩
    obtain ⟨F, hf, ha, hv⟩ := ih i.isLt
    obtain ⟨E, he, heA, heV, _⟩ := analytic_leg flow (hP i) (hB i) (h i)
    let g := fun y => ((0 : ℝ), F y)
    have hg : AnalyticAt ℝ g (v 0) := analyticAt_const.prod ha
    have hg0 : g (v 0) = (0, v i.val) := Prod.ext rfl hf
    refine ⟨E ∘ g, (congrArg E hg0).trans he, heA.comp_of_eq hg hg0, ?_⟩
    rw [← hg0] at heV
    filter_upwards [hv, hg.continuousAt.eventually heV] with y hy hleg
    intro a
    apply Prefix.snoc (i := i) (hy a)
    rw [perturbLast_eq_of_lt P B a i hn]
    simpa only [g, zero_mul, add_zero, Function.comp_apply] using hleg

/-- The complete terminal map is analytic near a given solution. With initial
data fixed, only the last leg varies, so its positive variation is unchanged. -/
theorem analytic_return (flow : AnalyticLegIVP) (hk : 0 < k)
    (hP : ∀ i, Deg k p (P i)) (hB : ∀ i, Deg k b (B i)) (h : Relation P B x y) :
    ∃ R : Plane → ℝ, R (0, x) = y ∧ AnalyticAt ℝ R (0, x) ∧
      (∀ᶠ z : Plane in 𝓝 (0, x), Relation (perturbLast P B z.1) B z.2 (R z)) ∧
      0 < deriv (fun a => R (a, x)) 0 := by
  obtain ⟨v, u, rfl, rfl, hu⟩ := h
  have legs (i : Fin k) : Leg (P i) (B i) (v i.val) (v (i.val + 1)) := ⟨u i, hu i⟩
  let i : Fin k := ⟨k - 1, by omega⟩
  have hi : i.val + 1 = k := Nat.sub_add_cancel hk
  obtain ⟨F, hf, ha, hv⟩ := analytic_prefix flow hP hB legs i.val i.isLt
  obtain ⟨E, he, heA, heV, hp⟩ := analytic_leg flow (hP i) (hB i) (legs i)
  let g : Plane → Plane := fun z => (z.1, F z.2)
  have hsnd : AnalyticAt ℝ (@Prod.snd ℝ ℝ) (0, v 0) := analyticAt_snd
  have hg : AnalyticAt ℝ g (0, v 0) := analyticAt_fst.prod (ha.comp_of_eq hsnd rfl)
  have hg0 : g (0, v 0) = (0, v i.val) := Prod.ext rfl hf
  rw [hi] at he
  refine ⟨E ∘ g, (congrArg E hg0).trans he, heA.comp_of_eq hg hg0, ?_, ?_⟩
  · rw [← hg0] at heV
    filter_upwards [hv.prod_inr_nhds (0 : ℝ), hg.continuousAt.eventually heV] with z hz hleg
    apply Prefix.relation
    have hl : Leg (perturbLast P B z.1 i) (B i) (F z.2) (E (g z)) := by
      rw [perturbLast, ite_eq_left hi]
      exact hleg
    have hs := Prefix.snoc (hz z.1) hl
    rwa [hi] at hs
  · simpa only [Function.comp_apply, g, hf] using hp

/-- Choose a single representative for the finitely many return map germs.
The neighborhoods can be separated before making any choices of values. -/
private theorem glue_returns {x : Fin N → ℝ} (hx : Function.Injective x)
    (R : Fin N → Plane → ℝ) :
    ∃ F : Plane → ℝ, ∀ i, F =ᶠ[𝓝 ((0, x i) : Plane)] R i := by
  classical
  have hd : Pairwise (fun i j => Disjoint (𝓝 ((0, x i) : Plane)) (𝓝 ((0, x j) : Plane))) :=
    fun _ _ hij => disjoint_nhds_nhds.mpr fun h => hij (hx (congrArg Prod.snd h))
  obtain ⟨s, hs, hsep⟩ := hd.exists_mem_filter_of_disjoint
  refine ⟨fun z => if h : ∃ j, z ∈ s j then R h.choose z else 0, fun i => ?_⟩
  filter_upwards [hs i] with z hz
  have h : ∃ j, z ∈ s j := ⟨i, hz⟩
  have he : h.choose = i := by
    by_contra hne
    exact Set.disjoint_left.mp (hsep hne) h.choose_spec hz
  rw [dite_eq_left h, he]

@[simp] theorem perturbLast_zero (P B : Fin k → Scalar) : perturbLast P B 0 = P := by
  funext i t r
  unfold perturbLast
  split <;> simp

/-- Isolation supplies the punctured nonvanishing condition. At a nearby
regular zero, restricting to its parameter gives the required local map. -/
private theorem displacement_data {R : Plane → ℝ}
    (hi : Isolated (PiecewiseClosed P B) x)
    (he : R (0, x) = x) (ha : AnalyticAt ℝ R (0, x))
    (hv : ∀ᶠ z : Plane in 𝓝 (0, x), Relation (perturbLast P B z.1) B z.2 (R z))
    (hp : 0 < deriv (fun a => R (a, x)) 0) :
    Shift.LocalData (fun a y => R (a, y) - y) x ∧
      ∀ᶠ z : Plane in 𝓝 (0, x), z.1 ≠ 0 → R z - z.2 = 0 →
        SimpleClosed (perturbLast P B z.1) B z.2 := by
  let f : Scalar := fun a y => R (a, y) - y
  have hf : AnalyticAt ℝ (Function.uncurry f) (0, x) := ha.sub analyticAt_snd
  have h0 : f 0 x = 0 := sub_eq_zero.mpr he
  have hpos : 0 < deriv (fun a => f a x) 0 := by
    unfold f
    rwa [deriv_sub_const]
  have hnear : ∀ᶠ y in 𝓝 x, Relation (perturbLast P B 0) B y (R (0, y)) :=
    (continuousAt_const.prodMk continuousAt_id).eventually hv
  rw [perturbLast_zero] at hnear
  have hiso : ∀ᶠ y in 𝓝[≠] x, f 0 y ≠ 0 := by
    filter_upwards [hi.2, hnear.filter_mono nhdsWithin_le_nhds] with y hy hyR
    intro hy0
    have heq : R (0, y) = y := sub_eq_zero.mp hy0
    rw [heq] at hyR
    exact hy (relation_self.mp hyR)
  refine ⟨Shift.LocalData.of_continuous
    (hf.eventually_analyticAt.mono fun _ h => h.continuousAt) h0 hiso hpos, ?_⟩
  filter_upwards [hv.eventually_nhds, Shift.regularNear_of_analytic hf h0 hpos.ne']
    with z hz hr
  intro hn hroot
  have heq : R z = z.2 := sub_eq_zero.mp hroot
  have hrel := hz.self_of_nhds
  rw [heq] at hrel
  exact ⟨hrel, fun y => R (z.1, y), heq,
    (continuousAt_const.prodMk continuousAt_id).eventually hz, hr hn hroot⟩

/-- An arbitrarily small nonzero perturbation of the last numerator preserves
the selected finite count, now with simple closed solutions. -/
theorem exists_small_shift (flow : AnalyticLegIVP) (hk : 0 < k)
    (hP : ∀ i, Deg k p (P i)) (hB : ∀ i, Deg k b (B i))
    (hn : Many (Isolated (PiecewiseClosed P B)) N) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, a ≠ 0 ∧ |a| < ε ∧ Many (SimpleClosed (perturbLast P B a) B) N := by
  obtain ⟨x, hx, hi⟩ := hn
  choose R he ha hv hp using fun i =>
    analytic_return flow hk hP hB (relation_self.mpr (hi i).1)
  obtain ⟨F, hF⟩ := glue_returns hx R
  let f : Scalar := fun a y => F (a, y) - y
  have data (i : Fin N) : Shift.LocalData f (x i) ∧
      ∀ᶠ z : Plane in 𝓝 (0, x i), z.1 ≠ 0 → f z.1 z.2 = 0 →
        SimpleClosed (perturbLast P B z.1) B z.2 := by
    refine displacement_data (R := F) (hi i) ((hF i).eq_of_nhds.trans (he i))
      ((ha i).congr (hF i).symm) ?_ ?_
    · filter_upwards [hv i, hF i] with z hz heq
      rwa [heq]
    · have heq : (fun a => F (a, x i)) =ᶠ[𝓝 (0 : ℝ)] fun a => R i (a, x i) :=
        (continuousAt_id.prodMk continuousAt_const).eventually (hF i)
      rw [heq.deriv_eq]
      exact hp i
  obtain ⟨a, hne, hlt, y, hy, hs⟩ := Shift.exists_shift_with hx (fun i => (data i).1)
    (P := fun a => SimpleClosed (perturbLast P B a) B) (fun i => (data i).2) hε
  exact ⟨a, hne, hlt, y, hy, fun i => (hs i).2⟩

/-- For a polygon, a common shift of the final equation suffices for all
the selected solutions. -/
theorem shift_simple_closed (flow : AnalyticLegIVP) (hk : 3 ≤ k)
    (hP : ∀ i, Deg k p (P i)) (hB : ∀ i, Deg k b (B i))
    (hn : Many (Isolated (PiecewiseClosed P B)) N) :
    ∃ a : ℝ, Many (SimpleClosed (perturbLast P B a) B) N := by
  obtain ⟨a, _, _, hs⟩ := exists_small_shift flow (by omega) hP hB hn zero_lt_one
  exact ⟨a, hs⟩

end Periodic.PiecewiseShift
