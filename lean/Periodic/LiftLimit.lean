-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
public import Periodic.PolygonFlow
@[expose] public section
noncomputable section

/-!
# The limit of the lifted equations on a fixed oval

The chart on each closed side is analytic in the level and the side parameter.
This allows the level to vary with the scalar unknown, even at a join.
-/

open Set Filter Topology
open scoped ContDiff

namespace Periodic.PolygonFlow
open Periodic.Polygon PolygonData Rays Oval Sections

variable {k : ℕ}

/-! ## Joint regularity and spatial derivatives -/

/-- Evaluate a partial derivative at a point depending on the parameters. -/
private theorem contDiffAt_deriv_eval
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {m n : WithTop ℕ∞} {q : E} (f : E → ℝ → G) (u : E → ℝ)
    (hf : ContDiffAt ℝ n (Function.uncurry f) (q, u q))
    (hu : ContDiffAt ℝ m u q) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (fun a => deriv (f a) (u a)) q :=
  (hf.fderiv (g := u) hu hmn).clm_apply (contDiffAt_const (c := (1 : ℝ)))

private def spatial (f : ℝ × Plane → ℝ) (q : ℝ × Plane) : ℝ :=
  deriv (fun x => f (q.1, q.2.1, x)) q.2.2

private theorem contDiffAt_spatial {m n : WithTop ℕ∞} {q : ℝ × Plane}
    {f : ℝ × Plane → ℝ} (hf : ContDiffAt ℝ n f q) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (spatial f) q := by
  refine contDiffAt_deriv_eval (fun (a : ℝ × Plane) x => f (a.1, a.2.1, x))
    (fun a => a.2.2) ?_ (by fun_prop) hmn
  exact hf.comp _ (f := fun p : (ℝ × Plane) × ℝ => (p.1.1, p.1.2.1, p.2)) (by fun_prop)

private theorem contDiffAt_slice {q : ℝ × Plane} {f : ℝ × Plane → ℝ}
    (hf : ContDiffAt ℝ 2 f q) :
    ContDiffAt ℝ 2 (fun z : Plane => f (q.1, z)) q.2 :=
  hf.comp q.2 (f := fun z => (q.1, z)) (by fun_prop)

/-- On a jointly open domain, joint C² regularity at parameter zero gives the
local bounds and convergence of scalar slices required for return dependence. -/
private theorem approaches_of_joint (g : ℝ → System k) (V : ℝ → Region k)
    (h : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, V 0 i t x →
      ContDiffAt ℝ 2 (fun p : ℝ × Plane => g p.1 i p.2.1 p.2.2) (0, t, x) ∧
      ∀ᶠ p : ℝ × Plane in 𝓝 (0, t, x), V p.1 i p.2.1 p.2.2) :
    Approaches (g 0) (V 0) g V := by
  refine ⟨?_, ?_, ?_⟩
  · intro i t ht x hx
    obtain ⟨hg, hV⟩ := h i t ht x hx
    refine ⟨contDiffAt_slice hg, ?_⟩
    have he : ContinuousAt (fun z : Plane => ((0 : ℝ), z)) (t, x) := by fun_prop
    exact (he.tendsto.eventually hV).filter_mono nhdsWithin_le_nhds
  · intro i t ht x hx
    obtain ⟨hg, hV⟩ := h i t ht x hx
    let f := fun p : ℝ × Plane => g p.1 i p.2.1 p.2.2
    have h₁ := contDiffAt_spatial (m := 1) hg (by norm_num)
    have h₂ := contDiffAt_spatial (m := 0) h₁ (by norm_num)
    let M := fun p => max |f p| (max |spatial f p| |spatial (spatial f) p|)
    have hM : ContinuousAt M (0, t, x) :=
      hg.continuousAt.abs.max (h₁.continuousAt.abs.max h₂.continuousAt.abs)
    have hpos : 0 ≤ M (0, t, x) := (abs_nonneg _).trans (le_max_left _ _)
    refine ⟨M (0, t, x) + 1, by positivity, ?_⟩
    have hb := hM.eventually_lt continuousAt_const (lt_add_one (M (0, t, x)))
    refine Eventually.filter_mono (f₂ := 𝓝 ((0 : ℝ), t, x)) ?_ ?_
    · rw [nhds_prod_eq]
      exact Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds
    filter_upwards [hV, hg.eventually (by norm_num), hb] with p hp hd hbound
    obtain ⟨h₀, h₁₂⟩ := max_le_iff.mp hbound.le
    exact ⟨hp, contDiffAt_slice hd, h₀, max_le_iff.mp h₁₂⟩
  · intro i t ht x hx
    have hg := (h i t (Ioo_subset_Icc_self ht) x hx).1
    have h₁ := contDiffAt_spatial (m := 1) hg (by norm_num)
    have he : Tendsto (fun p : Plane => (p.1, t, p.2)) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 x)
        (𝓝 (0, t, x)) := by
      have he' : ContinuousAt (fun p : Plane => (p.1, t, p.2)) (0, x) := by fun_prop
      exact he'.tendsto.mono_left (by
        rw [nhds_prod_eq]
        exact Filter.prod_mono nhdsWithin_le_nhds le_rfl)
    exact ⟨hg.continuousAt.tendsto.comp he, h₁.continuousAt.tendsto.comp he⟩

/-! ## Regularity of the level chart and the one-form -/

/-- Both velocities are jointly C² in level and time on an ambient
neighborhood, including when the side parameter is an endpoint. -/
private theorem chart_velocities (F : Frame k) (i : Fin k) {h t : ℝ}
    (hh : h ∈ Ioo 0 (rayWidth k ^ k)) (ht : t ∈ Icc (0 : ℝ) 1) :
    ContDiffAt ℝ 2 (fun q : Plane => deriv (z F i q.1) q.2) (h, t) ∧
    ContDiffAt ℝ 2 (fun q : Plane => zd F i q.1 q.2) (h, t) := by
  have hz : ContDiffAt ℝ 3 (fun q : Plane => z F i q.1 q.2) (h, t) :=
    (analyticAt_z F i hh ht).contDiffAt
  constructor
  · refine contDiffAt_deriv_eval (n := 3) (fun q : Plane => z F i q.1) Prod.snd
      ?_ (by fun_prop) (by norm_num)
    exact hz.comp ((h, t), t) (f := fun a : Plane × ℝ => (a.1.1, a.2)) (by fun_prop)
  · refine contDiffAt_deriv_eval (n := 3) (fun (q : Plane) r => z F i r q.2) Prod.fst
      ?_ (by fun_prop) (by norm_num)
    exact hz.comp ((h, t), h) (f := fun a : Plane × ℝ => (a.2, a.1.2)) (by fun_prop)

private theorem contDiffAt_sideTerm {p c : ℕ} (F : Frame k) {P C : System k}
    (hp : ∀ i, Deg k p (P i)) (hc : ∀ i, Deg k c (C i)) (i : Fin k)
    {Z : ℝ × Plane → Plane} {q : ℝ × Plane} (hZ : ContDiffAt ℝ 2 Z q) :
    ContDiffAt ℝ 2 (fun a => sideTerm F.L F.s P C i (Z a) a.2.2) q := by
  have hw := (Corner.contDiff_of_deg (deg_W F.L i) 2).contDiffAt.comp q hZ
  have hs := (Corner.contDiff_of_deg (F.s i).deg 2).contDiffAt.comp q hZ
  have hu : ContDiffAt ℝ 2 (fun a : ℝ × Plane => a.2.2) q := by fun_prop
  have hargs := hs.prodMk hu
  exact (hw.mul ((Corner.contDiff_of_deg (hc i) 2).contDiffAt.comp q hargs)).mul
    ((Corner.contDiff_of_deg (hp i) 2).contDiffAt.comp q hargs)

private theorem contDiffAt_dot {a v : ℝ × Plane → Plane} {q : ℝ × Plane}
    (ha : ContDiffAt ℝ 2 a q) (hv : ContDiffAt ℝ 2 v q) :
    ContDiffAt ℝ 2 (fun p => dot (a p) (v p)) q :=
  (ha.fst.mul hv.fst).add (ha.snd.mul hv.snd)

/-- The varying level stays in the chart and both denominators stay positive
near each admissible point of the zero-parameter slice. -/
private theorem lifted_joint {p b c : ℕ} (F : Frame k) {P B C : System k}
    (hp : ∀ i, Deg k p (P i)) (hb : ∀ i, Deg k b (B i)) (hc : ∀ i, Deg k c (C i))
    (δ : ℝ) (i : Fin k) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : ℝ)
    (hx : onLift F P B C δ 0 i t x) :
    ContDiffAt ℝ 2 (fun a : ℝ × Plane => lifted F P B C δ a.1 i a.2.1 a.2.2) (0, t, x) ∧
      ∀ᶠ a : ℝ × Plane in 𝓝 (0, t, x), onLift F P B C δ a.1 i a.2.1 a.2.2 := by
  let q : ℝ × Plane := (0, t, x)
  let level := fun a : ℝ × Plane => δ + a.1 * a.2.2
  let args := fun a : ℝ × Plane => (level a, a.2.1)
  let Z := fun a => z F i (level a) a.2.1
  let A := fun a => alpha F.L F.s P B C (Z a) a.2.2
  let w := fun a => zd F i (level a) a.2.1
  let den := fun a => liftDenom a.1 (A a) (w a)
  have hl : ContDiffAt ℝ 2 level q := by unfold level; fun_prop
  have hargs : ContDiffAt ℝ 2 args q := hl.prodMk (by fun_prop)
  have hl₀ : level q ∈ Ioo 0 (rayWidth k ^ k) := hx.1.1
  have hZ : ContDiffAt ℝ 2 Z q :=
    (analyticAt_z F i hl₀ ht).contDiffAt.comp q (f := args) hargs
  have hD : ContDiffAt ℝ 2 (fun a => D F.L F.s B C (Z a) a.2.2) q := by
    unfold D
    exact ContDiffAt.sum fun j _ => contDiffAt_sideTerm F hb hc j hZ
  have hD₀ : 0 < D F.L F.s B C (Z q) q.2.2 := hx.1.2
  have hA : ContDiffAt ℝ 2 A q := by
    refine (hD.inv hD₀.ne').smul ?_
    unfold Polygon.omega
    exact ContDiffAt.sum fun j _ => (contDiffAt_sideTerm F hp hc j hZ).smul contDiffAt_const
  obtain ⟨hv, hw⟩ := chart_velocities F i hl₀ ht
  have hden : ContDiffAt ℝ 2 den q :=
    contDiffAt_const.sub (contDiffAt_fst.mul (contDiffAt_dot hA (hw.comp q (f := args) hargs)))
  have hden₀ : 0 < den q := by simp [den, liftDenom, q]
  refine ⟨(contDiffAt_dot hA (hv.comp q (f := args) hargs)).div hden hden₀.ne', ?_⟩
  filter_upwards [hl.continuousAt.eventually (isOpen_Ioo.eventually_mem hl₀),
    hD.continuousAt.eventually (lt_mem_nhds hD₀),
    hden.continuousAt.eventually (lt_mem_nhds hden₀)] with a ha hd he
  exact ⟨⟨ha, hd⟩, he⟩

/-- At a fixed level, the lifted equations tend to the oval equations with
their first spatial derivatives, with local bounds through order two. -/
theorem approaches_lift {k p b c : ℕ} (F : PolygonData.Frame k) {P B C : System k}
    (hp : ∀ i, Deg k p (P i)) (hb : ∀ i, Deg k b (B i)) (hc : ∀ i, Deg k c (C i))
    (δ : ℝ) :
    Approaches (oval F P B C δ) (onOval F B C δ) (lifted F P B C δ) (onLift F P B C δ) := by
  have hg : lifted F P B C δ 0 = oval F P B C δ := by
    funext i t x
    simp [lifted, liftSlope, liftDenom, oval]
  have hV : onLift F P B C δ 0 = onOval F B C δ := by
    funext i t x
    simp [onLift, liftDenom]
  rw [← hg, ← hV]
  exact approaches_of_joint _ _ (lifted_joint F hp hb hc δ)

end Periodic.PolygonFlow
