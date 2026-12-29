-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
public import Periodic.Endpoint
public import Periodic.PolygonFlow
@[expose] public section
noncomputable section
open Real Set Filter Topology

namespace Periodic.PolygonFlow
open Stability

variable {k : ℕ}

/-- Joint regularity of the derivative in the second coordinate. -/
private theorem partial_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → ℝ → E} {t x : ℝ} {n : WithTop ℕ∞}
    (hg : ContDiffAt ℝ (n + 1) (Function.uncurry g) (t, x)) :
    ContDiffAt ℝ n (fun q : Plane => deriv (g q.1) q.2) (t, x) := by
  have hd : ContDiffAt ℝ n (fun q : Plane => fderiv ℝ (g q.1) q.2) (t, x) :=
    ContDiffAt.fderiv (f := fun q : Plane => g q.1) (g := Prod.snd)
      (hg.comp ((t, x), x) (contDiffAt_fst.fst.prodMk contDiffAt_snd)) contDiffAt_snd le_rfl
  exact hd.clm_apply (contDiffAt_const (c := (1 : ℝ)))

/-- Along an admissible leg the scalar first variation applies up to both joins. -/
private theorem ready_of_regular {f : System k} {U : Region k} (hreg : Regular f U)
    {i : Fin k} {u : ℝ → ℝ} (hU : ∀ t ∈ Icc (0 : ℝ) 1, U i t (u t))
    (hs : Solves (f i) 0 1 u) : Ready (f i) 0 1 u := by
  refine ⟨hs, fun t ht => ?_⟩
  filter_upwards [self_mem_nhdsWithin, (hreg i t ht _ (hU t ht)).2] with q hq hmem
  have h := (hreg i q.1 hq.1 q.2 hmem).1
  exact ⟨h.continuousAt, (partial_snd (n := 1) h).continuousAt,
    h.comp q.2 (contDiffAt_const.prodMk contDiffAt_id)⟩

/-- The composition of the first `j` scalar transition maps. -/
private def transition (f : System k) : ℕ → ℝ → ℝ
  | 0 => id
  | j + 1 => if hj : j < k then terminalMap (f ⟨j, hj⟩) 0 1 ∘ transition f j
    else transition f j

/-- Uniqueness identifies each successive endpoint, and the chain rule multiplies
the scalar first variations along the same path. -/
private theorem transition_of_connects {f : System k} {U : Region k} (hreg : Regular f U)
    (hvar : FirstVariation) {x y : ℝ} (h : Connects f U x y) :
    transition f k x = y ∧ 0 < deriv (transition f k) x := by
  obtain ⟨v, u, rfl, rfl, hu⟩ := h
  let factor (i : Fin k) := exp (logDerivative (f i) 0 1 (u i))
  suffices ∀ (j : ℕ) (hj : j ≤ k), transition f j (v 0) = v j ∧
      HasDerivAt (transition f j) (∏ i : Fin j, factor (i.castLE hj)) (v 0) by
    obtain ⟨hval, hd⟩ := this k le_rfl
    refine ⟨hval, ?_⟩
    rw [hd.deriv]
    exact Finset.prod_pos fun _ _ => exp_pos _
  intro j hj
  induction j with
  | zero =>
    refine ⟨rfl, ?_⟩
    simpa only [transition, Fin.prod_univ_zero] using hasDerivAt_id (v 0)
  | succ j ih =>
    have hjk : j < k := hj
    let i : Fin k := ⟨j, hjk⟩
    obtain ⟨hval, hd⟩ := ih hjk.le
    obtain ⟨h₀, h₁, hU, hs⟩ := hu i
    have hr := ready_of_regular hreg hU hs
    have hstart : u i 0 = transition f j (v 0) := h₀.trans hval.symm
    rw [transition, dite_eq_left hjk]
    constructor
    · rw [Function.comp_apply, ← hstart]
      exact (ready_unique zero_lt_one hr).trans h₁
    · rw [Fin.prod_univ_castSucc, mul_comm]
      exact (hvar (f i) 0 1 zero_lt_one (u i) hr).comp_of_eq _ hd hstart

/-- A return germ for a regular list of scalar equations has positive derivative. -/
theorem positive_multiplier {k : ℕ} {f : System k} {U : Region k} (hreg : Regular f U)
    {x m : ℝ} {R : ℝ → ℝ} (hgerm : ∀ᶠ z in 𝓝 x, Connects f U z (R z))
    (hd : HasDerivAt R m x) (hvar : Stability.FirstVariation) : 0 < m := by
  have h := hgerm.mono fun _ hz => transition_of_connects hreg hvar hz
  have heq : transition f k =ᶠ[𝓝 x] R := h.mono fun _ hz => hz.1
  rw [← hd.deriv, ← heq.deriv_eq]
  exact h.self_of_nhds.2

open Periodic.Polygon PolygonData Rays Oval Sections

/-- At each admissible lifted point the level stays in the chart and both
denominators stay positive. This works for any fixed lift parameter. -/
theorem lifted_regular {k p b c : ℕ} (F : PolygonData.Frame k) {P B C : System k}
    (hp : ∀ i, Deg k p (P i)) (hb : ∀ i, Deg k b (B i)) (hc : ∀ i, Deg k c (C i))
    (δ ε : ℝ) : Regular (lifted F P B C δ ε) (onLift F P B C δ ε) := by
  intro i t ht x hx
  let q : Plane := (t, x)
  let level (a : Plane) := δ + ε * a.2
  let Z (a : Plane) := z F i (level a) a.1
  have hl : ContDiffAt ℝ 2 level q := contDiffAt_const.add (contDiffAt_const.mul contDiffAt_snd)
  have hlevel : level q ∈ Ioo 0 (rayWidth k ^ k) := hx.1.1
  have hz := analyticAt_z F i hlevel ht
  let args (a : Plane) := (level a, a.1)
  have hargs : ContDiffAt ℝ 2 args q := hl.prodMk contDiffAt_fst
  have hZ : ContDiffAt ℝ 2 Z q := hz.contDiffAt.comp q (f := args) hargs
  -- Differentiate the chart before substituting the varying level.
  have hv : ContDiffAt ℝ 2 (fun a : Plane => deriv (z F i (level a)) a.1) q := by
    have hchart : ContDiffAt ℝ (2 + 1) (Function.uncurry (z F i)) (level q, t) :=
      hz.contDiffAt
    exact (partial_snd (n := 2) hchart).comp q (f := args) hargs
  have hw : ContDiffAt ℝ 2 (fun a : Plane => zd F i (level a) a.1) q := by
    have hflip : ContDiffAt ℝ (2 + 1) (Function.uncurry (fun t h => z F i h t))
        (t, level q) := hz.contDiffAt.comp (t, level q) (f := Prod.swap)
          (contDiffAt_snd.prodMk contDiffAt_fst)
    exact (partial_snd (n := 2) hflip).comp q (f := fun a => (a.1, level a))
      (contDiffAt_fst.prodMk hl)
  -- The two polynomial sums use the same weights and side coordinates.
  have hterm {d : ℕ} {G : System k} (hg : ∀ j, Deg k d (G j)) (j : Fin k) :
      ContDiffAt ℝ 2 (fun a => sideTerm F.L F.s G C j (Z a) a.2) q := by
    have hW := (Corner.contDiff_of_deg (deg_W F.L j) 2).contDiffAt.comp q hZ
    have hs := (Corner.contDiff_of_deg (F.s j).deg 2).contDiffAt.comp q hZ
    have hargs := hs.prodMk contDiffAt_snd
    exact (hW.mul ((Corner.contDiff_of_deg (hc j) 2).contDiffAt.comp q hargs)).mul
      ((Corner.contDiff_of_deg (hg j) 2).contDiffAt.comp q hargs)
  have hD : ContDiffAt ℝ 2 (fun a => D F.L F.s B C (Z a) a.2) q := by
    unfold D
    exact ContDiffAt.sum fun j _ => hterm hb j
  have hpos : 0 < D F.L F.s B C (Z q) q.2 := hx.1.2
  let A (a : Plane) := alpha F.L F.s P B C (Z a) a.2
  have hA : ContDiffAt ℝ 2 A q := by
    refine (hD.inv hpos.ne').smul ?_
    unfold Polygon.omega
    exact ContDiffAt.sum fun j _ => (hterm hp j).smul contDiffAt_const
  have hdot {v : Plane → Plane} (h : ContDiffAt ℝ 2 v q) :
      ContDiffAt ℝ 2 (fun a => dot (A a) (v a)) q :=
    (hA.fst.mul h.fst).add (hA.snd.mul h.snd)
  let den (a : Plane) := liftDenom ε (A a) (zd F i (level a) a.1)
  have hden : ContDiffAt ℝ 2 den q := contDiffAt_const.sub (contDiffAt_const.mul (hdot hw))
  have hdenpos : 0 < den q := hx.2
  refine ⟨(hdot hv).div hden hdenpos.ne', Eventually.filter_mono nhdsWithin_le_nhds ?_⟩
  filter_upwards [hl.continuousAt.eventually (isOpen_Ioo.eventually_mem hlevel),
    hD.continuousAt.eventually (lt_mem_nhds hpos),
    hden.continuousAt.eventually (lt_mem_nhds hdenpos)] with a ha hd he
  exact ⟨⟨ha, hd⟩, he⟩

end Periodic.PolygonFlow
