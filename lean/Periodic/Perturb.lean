-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Flow
public import Periodic.Profile
@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Periodic

def shifted (g : Scalar) : Family := fun a t y => g t y + a

@[simp] theorem shifted_zero (g : Scalar) : shifted g 0 = g := by
  funext t y; simp [shifted]

theorem shifted_trig {n d : ℕ} {g : Scalar} (hg : TrigEquation n d g) (a : ℝ) :
    TrigEquation n d (shifted g a) := by
  classical
  obtain ⟨b, hb, rfl⟩ := hg
  let b' := fun j t => b j t + if j = 0 then a else 0
  refine ⟨b', fun j => Profile.trig_add (hb j) (Profile.trig_const d _), ?_⟩
  funext t y
  simp [b', shifted, scalarEq, add_mul, Finset.sum_add_distrib, ite_mul]

theorem valid_simple {G : Family} {T : ℝ} {U : Motion} {z : Plane}
    (hv : ValidMotion G T U z) (hz : displacement U T z.1 z.2 = 0)
    (hd : deriv (displacement U T z.1) z.2 ≠ 0) :
    SimplePath (G z.1) T z.2 := by
  refine ⟨U z, hv.2.1, hv.1, sub_eq_zero.mp hz, ?_⟩
  intro he
  apply hd
  rw [hv.2.2.deriv, he, Real.exp_zero, sub_self]

theorem shift_simple_paths (flow : AnalyticIVP) {g : Scalar} {T : ℝ} (hT : 0 < T)
    (hg : ∀ z, AnalyticAt ℝ (Function.uncurry g) z) {N : ℕ}
    (hn : Many (Isolated (Fixed g T)) N) :
    ∃ a : ℝ, Many (SimplePath (shifted g a) T) N := by
  obtain ⟨x, hx, hi⟩ := hn
  obtain ⟨U, hU⟩ := flow (shifted g) T hT
  let f := displacement U T
  have data (i : Fin N) : Shift.LocalData f (x i) ∧
      ∀ᶠ z : Plane in 𝓝 (0,x i), z.1 ≠ 0 → f z.1 z.2 = 0 →
        SimplePath (shifted g z.1) T z.2 := by
    obtain ⟨⟨u, hu, hux, huT⟩, hi'⟩ := hi i
    have hu' : Solves (shifted g 0) 0 T u := by simpa
    have ha : ∀ t ∈ Icc 0 T, AnalyticAt ℝ (Family.atPoint (shifted g)) (0,t,u t) :=
      fun t _ => by
        have snd : AnalyticAt ℝ (@Prod.snd ℝ Plane) ((0:ℝ),t,u t) := analyticAt_snd
        exact ((hg _).comp snd).add analyticAt_fst
    have facts := hU u hu' ha
    rw [hux] at facts
    obtain ⟨he, hana, hvalid, _, hvar⟩ := facts
    have h0 : f 0 (x i) = 0 := sub_eq_zero.mpr ((he (right_mem_Icc.mpr hT.le)).trans huT)
    have hnear : ∀ᶠ y in 𝓝 (x i), ValidMotion (shifted g) T U (0,y) :=
      (continuousAt_const.prodMk continuousAt_id).eventually hvalid
    have his : ∀ᶠ y in 𝓝[≠] (x i), f 0 y ≠ 0 := by
      filter_upwards [hi', hnear.filter_mono nhdsWithin_le_nhds] with y hy hv
      intro hy0
      apply hy
      exact ⟨U (0,y), by simpa using hv.2.1, hv.1, sub_eq_zero.mp hy0⟩
    have hp : 0 < deriv (fun p => f p (x i)) 0 := by
      rw [show f = _ from (rfl : f = displacement U T),
        hvar (fun p t y => by simp [shifted]), shifted_zero]
      exact positive_variation hT (analytic_deriv_along hg hu)
    refine ⟨Shift.LocalData.of_continuous
      (hana.eventually_analyticAt.mono fun _ h => h.continuousAt) h0 his hp, ?_⟩
    filter_upwards [hvalid, Shift.regularNear_of_analytic hana h0 hp.ne'] with z hv hr
    exact fun hn hz => valid_simple hv hz (hr hn hz)
  obtain ⟨a, _, _, hs⟩ := Shift.exists_shift_with hx (fun i => (data i).1)
    (P := fun t y => SimplePath (shifted g t) T y) (fun i => (data i).2) zero_lt_one
  obtain ⟨y, hy, hv⟩ := hs
  exact ⟨a, y, hy, fun i => (hv i).2⟩

/-- The local simple root branch. The roles of the two coordinates are
interchanged so the inverse theorem used in the shift applies again. -/
theorem root_branch {f : Scalar} {x : ℝ}
    (ha : AnalyticAt ℝ (Function.uncurry f) (0,x))
    (hf : f 0 x = 0) (hd : deriv (f 0) x ≠ 0) :
    ∃ b : ℝ → ℝ, Tendsto b (𝓝 0) (𝓝 x) ∧
      ∀ᶠ p in 𝓝 (0:ℝ), f p (b p) = 0 ∧ deriv (f p) (b p) ≠ 0 := by
  let g : Scalar := fun y p => f p (x + y)
  let H : Plane → Plane := fun z => (z.2,x+z.1)
  have hH : AnalyticAt ℝ H (0,0) := analyticAt_snd.prod (analyticAt_const.add analyticAt_fst)
  have hg : AnalyticAt ℝ (Function.uncurry g) (0,0) :=
    (show AnalyticAt ℝ (Function.uncurry f) (H (0,0)) by simpa [H]).comp hH
  have hD : deriv (fun t => g t 0) 0 ≠ 0 := by
    have hdf := differentiableAt_of_deriv_ne_zero hd
    have h := (show HasDerivAt (f 0) (deriv (f 0) x) (x+0) by
      simpa using hdf.hasDerivAt).comp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).const_add x)
    simpa [g, Function.comp_def, h.deriv] using
      (show deriv ((f 0) ∘ (fun t => x + t)) 0 ≠ 0 by rw [h.deriv, mul_one]; exact hd)
  obtain ⟨r, hr, hr0, hroot⟩ := Shift.exists_analytic_graph hg (by simpa [g]) hD
  have ht : Tendsto (fun p => (r p,p)) (𝓝 0) (𝓝 ((0,0) : Plane)) := by
    simpa [hr0] using hr.continuousAt.tendsto.prodMk_nhds (tendsto_id (x := 𝓝 (0:ℝ)))
  let b := fun p => x + r p
  have hb : Tendsto b (𝓝 0) (𝓝 x) := by
    simpa [b,hr0] using (hr.continuousAt.const_add x).tendsto
  have hz : Tendsto (fun p => (p,b p)) (𝓝 0) (𝓝 ((0,x) : Plane)) :=
    tendsto_id.prodMk_nhds hb
  have hder (z : Plane) (h : DifferentiableAt ℝ (Function.uncurry f) z) :
      deriv (f z.1) z.2 = fderiv ℝ (Function.uncurry f) z (0,1) :=
    by
      rcases z with ⟨t,y⟩
      have hp : HasDerivAt (fun v => (t,v)) (0,1) y :=
        (hasDerivAt_const y t).prodMk (hasDerivAt_id' y)
      exact (h.hasFDerivAt.comp_hasDerivAt y hp).deriv
  have hc := ha.fderiv.continuousAt.clm_apply (continuousAt_const (y := ((0,1):Plane)))
  have hd' : fderiv ℝ (Function.uncurry f) (0,x) (0,1) ≠ 0 :=
    (hder (0,x) ha.differentiableAt) ▸ hd
  refine ⟨b, hb, ?_⟩
  filter_upwards [ht.eventually hroot, hz.eventually ha.eventually_analyticAt,
    hz.eventually (hc.eventually_ne hd')] with p hp hpa hne
  refine ⟨hp.mpr rfl, ?_⟩
  exact ne_of_eq_of_ne (hder (p,b p) hpa.differentiableAt) hne

end Periodic
