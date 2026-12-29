-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
public import Periodic.Perturb
public import Periodic.AbelUniqueness
public import Periodic.Ordering
@[expose] public section
noncomputable section
open Real Set Filter Topology

namespace Periodic.Upper

open Profile

variable {d e N : ℕ} {p g : ℝ → ℝ}

private theorem analytic_trig (hp : Trig d p) (t : ℝ) : AnalyticAt ℝ p t := by
  obtain ⟨f, hf, he⟩ := hp
  rw [show p = fun s => f (cos s) (sin s) from funext he]
  exact (hf.analytic _).comp (Real.analyticAt_cos.prod Real.analyticAt_sin)

private def perturbed (p g : ℝ → ℝ) : Family :=
  fun δ => abel (A (perturb p g δ) g) g

private theorem perturbed_zero (p g : ℝ → ℝ) : perturbed p g 0 = abel (A p g) g := by
  simp only [perturbed, perturb_zero]

/-- Differentiating the profile in time leaves the parameter dependence polynomial. -/
private theorem analytic_perturbed (hp : Trig d p) (hg : Trig e g) (z : ℝ × ℝ × ℝ) :
    AnalyticAt ℝ (Family.atPoint (perturbed p g)) z := by
  have ht : AnalyticAt ℝ (fun w : ℝ × ℝ × ℝ => w.2.1) z := analyticAt_fst.comp analyticAt_snd
  have hy : AnalyticAt ℝ (fun w : ℝ × ℝ × ℝ => w.2.2) z := analyticAt_snd.comp analyticAt_snd
  have hgt := (analytic_trig hg _).comp ht
  have hq := ((analytic_trig hp _).comp ht).add (analyticAt_fst.mul hgt)
  have hdq := ((analytic_trig (trig_deriv hp) _).comp ht).add
    (analyticAt_fst.mul ((analytic_trig (trig_deriv hg) _).comp ht))
  change AnalyticAt ℝ (fun w : ℝ × ℝ × ℝ =>
    A (perturb p g w.1) g w.2.1 * w.2.2 ^ 3 + g w.2.1 * w.2.2 ^ 2) z
  simp only [A, deriv_perturb hp hg, perturb]
  exact ((hq.neg.mul (hdq.add hgt)).mul (hy.pow 3)).add (hgt.mul (hy.pow 2))

/-- On the graph 1/p the scalar linearization has coefficient 3A/p² + 2g/p.
The logarithmic derivative of p integrates to zero, leaving the integral of A/p². -/
theorem reciprocal_exponent (hp : Trig d p) (hg : Trig e g) (hpos : ∀ t, 0 < p t) :
    exponent (abel (A p g) g) turn (fun t => 1 / p t) =
      ∫ t in (0:ℝ)..turn, A p g t / p t ^ 2 := by
  have hd (t : ℝ) : deriv (abel (A p g) g t) (1 / p t) =
      3 * (A p g t / p t ^ 2) + 2 * (g t / p t) := by
    have hy := hasDerivAt_id' (1 / p t)
    have h := (((hy.pow 3).const_mul (A p g t)).add ((hy.pow 2).const_mul (g t))).deriv
    refine h.trans ?_
    norm_num
    ring
  have hc : Continuous (fun t => A p g t / p t ^ 2) :=
    (trig_A hp hg).continuous.div (hp.continuous.pow 2) (fun t => pow_ne_zero 2 (hpos t).ne')
  have hb : Continuous (fun t => g t / p t) :=
    hg.continuous.div hp.continuous (fun t => (hpos t).ne')
  have hi := integral_A_div_sq hp hg hpos 0
  rw [zero_add] at hi
  simp only [exponent, hd]
  rw [intervalIntegral.integral_add ((hc.const_mul 3).intervalIntegrable _ _)
    ((hb.const_mul 2).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, turn, hi]
  ring

/-- The return map is the identity plus the displacement. Its derivative
differs from one at every simple zero of the displacement. -/
private theorem simple_of_root {G : Family} {U : Motion} {a x : ℝ}
    (hv : ∀ᶠ z in 𝓝 ((a,x) : Plane), ValidMotion G turn U z)
    (hz : displacement U turn a x = 0) (hd : deriv (displacement U turn a) x ≠ 0) :
    Simple (G a) turn x := by
  have h := hv.self_of_nhds
  have hnear : ∀ᶠ y in 𝓝 x, ValidMotion G turn U (a,y) :=
    (continuousAt_const.prodMk continuousAt_id).eventually hv
  refine ⟨⟨U (a,x), h.2.1, h.1, sub_eq_zero.mp hz⟩,
    fun y => displacement U turn a y + y, by simp [hz], ?_, _,
    (differentiableAt_of_deriv_ne_zero hd).hasDerivAt.add (hasDerivAt_id' x), ?_⟩
  · filter_upwards [hnear] with y hy
    exact ⟨U (a,y), hy.2.1, hy.1, by simp [displacement]⟩
  · simpa using hd

/-- A multiplier different from one makes the distinguished periodic solution simple. -/
theorem reciprocal_positiveGraph (flow : AnalyticIVP) (hp : Trig d p) (hg : Trig e g)
    (hpos : ∀ t, 0 < p t) (hm : exp (∫ t in (0:ℝ)..turn, A p g t / p t ^ 2) ≠ 1) :
    PositiveGraph (abel (A p g) g) turn (fun t => 1 / p t) := by
  let v := fun t => 1 / p t
  have hs : Solves (abel (A p g) g) 0 turn v :=
    fun t _ => hasDerivAt_reciprocal hp hpos g t
  have hper : p turn = p 0 := by simpa [turn] using trig_periodic hp 0
  have hcl : v turn = v 0 := by simp [v, hper]
  refine ⟨hs, hcl, fun t _ => one_div_pos.mpr (hpos t), ?_⟩
  obtain ⟨U,hU⟩ := flow (perturbed p g) turn turn_pos
  have hs' : Solves (perturbed p g 0) 0 turn v := by rwa [perturbed_zero]
  obtain ⟨he, _, hv, _⟩ := hU v hs' (fun _ _ => analytic_perturbed hp hg _)
  have hz : displacement U turn 0 (v 0) = 0 :=
    sub_eq_zero.mpr ((he (right_mem_Icc.mpr turn_pos.le)).trans hcl)
  have heq : exponent (perturbed p g 0) turn (U (0,v 0)) =
      exponent (abel (A p g) g) turn v := by
    rw [perturbed_zero]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le turn_pos.le]
    intro t ht
    exact congrArg (deriv (abel (A p g) g t)) (he ht)
  have hd : deriv (displacement U turn 0) (v 0) ≠ 0 := by
    rw [hv.self_of_nhds.2.2.deriv, heq, reciprocal_exponent hp hg hpos]
    exact sub_ne_zero.mpr hm
  rw [← perturbed_zero]
  exact simple_of_root hv hz hd

/-- Endpoint uniqueness identifies the given local return map with the one
from the analytic flow, so simplicity passes to its displacement. -/
private theorem displacement_deriv_ne_zero (hp : Trig d p) (hg : Trig e g)
    {x : ℝ} {U : Motion} (hs : Simple (abel (A p g) g) turn x)
    (hv : ∀ᶠ z in 𝓝 ((0,x) : Plane), ValidMotion (perturbed p g) turn U z) :
    deriv (displacement U turn 0) x ≠ 0 := by
  obtain ⟨_, R, _, hR, m, hm, hne⟩ := hs
  have hnear : ∀ᶠ y in 𝓝 x, ValidMotion (perturbed p g) turn U (0,y) :=
    (continuousAt_const.prodMk continuousAt_id).eventually hv
  have he : displacement U turn 0 =ᶠ[𝓝 x] R - id := by
    filter_upwards [hnear, hR] with y hy hyR
    have hsol : Solves (abel (A p g) g) 0 turn (U (0,y)) := by
      rw [← perturbed_zero]
      exact hy.2.1
    exact congrArg (fun z => z - y) (abel_ends_unique (trig_A hp hg).continuous
      hg.continuous turn_pos.le ⟨_, hsol, hy.1, rfl⟩ hyR)
  rw [he.deriv_eq, (hm.sub (hasDerivAt_id x)).deriv]
  exact sub_ne_zero.mpr hne

/-- The two exact solutions zero and 1/p bound a graph on the entire turn
as soon as they bound its initial value. -/
private theorem between_solutions (hp : Trig d p) (hg : Trig e g) (hpos : ∀ t, 0 < p t)
    {v : ℝ → ℝ} (hv : Solves (abel (A p g) g) 0 turn v)
    (h₀ : 0 < v 0) (h₁ : v 0 < 1 / p 0) :
    (∀ t ∈ Icc 0 turn, 0 < v t) ∧ ∀ t ∈ Icc 0 turn, v t < 1 / p t := by
  have ha := analyticEquation (abel_trig (trig_A hp hg) (trig_mono hg (by omega)))
  have hz : Solves (abel (A p g) g) 0 turn (fun _ => 0) := by
    intro t _
    simpa [abel] using hasDerivAt_const t (0 : ℝ)
  have hr : Solves (abel (A p g) g) 0 turn (fun t => 1 / p t) :=
    fun t _ => hasDerivAt_reciprocal hp hpos g t
  exact ⟨order_paths hz hv (fun _ _ => ha _) h₀, order_paths hv hr (fun _ _ => ha _) h₁⟩

/-- Continue one simple fixed point, retaining a positive graph strictly below
the perturbed reciprocal. Only the initial values need a continuity estimate. -/
private theorem continue_graph (flow : AnalyticIVP) (hp : Trig d p) (hg : Trig e g)
    (hpos : ∀ t, 0 < p t) {u : ℝ → ℝ} (hu : PositiveGraph (abel (A p g) g) turn u)
    (hlt : u 0 < 1 / p 0) :
    ∃ b : ℝ → ℝ, Tendsto b (𝓝 0) (𝓝 (u 0)) ∧
      ∀ᶠ δ in 𝓝 (0:ℝ), ∃ v : ℝ → ℝ, v 0 = b δ ∧
        PositiveGraph (perturbed p g δ) turn v ∧
        ∀ t ∈ Icc 0 turn, v t < 1 / perturb p g δ t := by
  obtain ⟨U,hU⟩ := flow (perturbed p g) turn turn_pos
  have hs : Solves (perturbed p g 0) 0 turn u := by
    rw [perturbed_zero]
    exact hu.1
  obtain ⟨he, ha, hv, _⟩ := hU u hs (fun _ _ => analytic_perturbed hp hg _)
  have hz : displacement U turn 0 (u 0) = 0 :=
    sub_eq_zero.mpr ((he (right_mem_Icc.mpr turn_pos.le)).trans hu.2.1)
  obtain ⟨b, hb, hr⟩ := root_branch ha hz (displacement_deriv_ne_zero hp hg hu.2.2.2 hv)
  have hb' : Tendsto (fun δ => (δ,b δ)) (𝓝 0) (𝓝 ((0,u 0) : Plane)) :=
    tendsto_id.prodMk_nhds hb
  have hq : Tendsto (fun δ => perturb p g δ 0) (𝓝 0) (𝓝 (p 0)) := by
    have hc : Continuous (fun δ => perturb p g δ 0) := by
      unfold perturb
      fun_prop
    simpa only [perturb_zero] using hc.tendsto 0
  have htop := hb.eventually_lt (tendsto_const_nhds.div hq (hpos 0).ne') hlt
  have hbot := hb.eventually (lt_mem_nhds (hu.2.2.1 0 (left_mem_Icc.mpr turn_pos.le)))
  refine ⟨b, hb, ?_⟩
  filter_upwards [hr, hb'.eventually hv.eventually_nhds, eventually_perturb_pos hp hg hpos,
    hbot, htop] with δ hroot hvalid hδ h₀ h₁
  have h := hvalid.self_of_nhds
  have hi : U (δ,b δ) 0 = b δ := h.1
  have hcl : U (δ,b δ) turn = b δ := sub_eq_zero.mp hroot.1
  obtain ⟨hlo, hhi⟩ := between_solutions (trig_perturb hp hg δ) hg hδ h.2.1
    (hi.symm ▸ h₀) (hi.symm ▸ h₁)
  refine ⟨U (δ,b δ), hi, ⟨h.2.1, hcl.trans hi.symm, hlo, ?_⟩, hhi⟩
  rw [hi]
  exact simple_of_root hvalid hroot.1 hroot.2

/-- Every sufficiently small nonzero perturbation makes the upper graph simple
and preserves the finite collection of distinct simple graphs below it. -/
theorem eventually_perturb_graphs (flow : AnalyticIVP) (hp : Trig d p) (hg : Trig e g)
    (hpos : ∀ t, 0 < p t) (hne : ∃ t, g t ≠ 0) {u : Fin N → ℝ → ℝ}
    (hinj : Function.Injective (fun i => u i 0))
    (hu : ∀ i, PositiveGraph (abel (A p g) g) turn (u i) ∧ u i 0 < 1 / p 0) :
    ∀ᶠ δ in 𝓝[≠] (0:ℝ), (∀ t, 0 < perturb p g δ t) ∧
      PositiveGraph (abel (A (perturb p g δ) g) g) turn (fun t => 1 / perturb p g δ t) ∧
      ∃ v : Fin N → ℝ → ℝ, Function.Injective (fun i => v i 0) ∧
        ∀ i, PositiveGraph (abel (A (perturb p g δ) g) g) turn (v i) ∧
          ∀ t ∈ Icc 0 turn, v i t < 1 / perturb p g δ t := by
  choose b hb hv using fun i => continue_graph flow hp hg hpos (hu i).1 (hu i).2
  have hdistinct := eventually_inj hinj hb
  have hall := eventually_all.mpr hv
  have hm := eventually_exp_integral_A_ne_one hp hg hpos hne 0
  rw [zero_add] at hm
  filter_upwards [hm, (eventually_perturb_pos hp hg hpos).filter_mono nhdsWithin_le_nhds,
    hdistinct.filter_mono nhdsWithin_le_nhds, hall.filter_mono nhdsWithin_le_nhds]
    with δ hmδ hposδ hiδ hvδ
  choose v hinit hgraphs using hvδ
  refine ⟨hposδ, reciprocal_positiveGraph flow (trig_perturb hp hg δ) hg hposδ hmδ,
    v, ?_, hgraphs⟩
  intro i j hij
  exact hiδ ((hinit i).symm.trans (hij.trans (hinit j)))

/-- With the quadratic coefficient prescribed, the upper hyperbolic graph
costs at most twice the larger degree of the profile and the coefficient. -/
theorem withQuadratic (flow : AnalyticIVP) (hp : Trig d p) (hg : Trig e g)
    (hpos : ∀ t, 0 < p t) (hsign : BothSigns g) {u : Fin N → ℝ → ℝ}
    (hinj : Function.Injective (fun i => u i 0))
    (hu : ∀ i, PositiveGraph (abel (A p g) g) turn (u i) ∧
      ∀ t ∈ Icc 0 turn, u i t < 1 / p t) :
    ∀ D, 2 * max d e ≤ D → WithQuadratic g D N := by
  obtain ⟨t, ht⟩ := hsign.2
  obtain ⟨δ, hδ, hupper, hlower⟩ :=
    (eventually_perturb_graphs flow hp hg hpos ⟨t, ht.ne'⟩ hinj
      (fun i => ⟨(hu i).1, (hu i).2 0 (left_mem_Icc.mpr turn_pos.le)⟩)).exists
  intro D hD
  exact ⟨A (perturb p g δ) g, perturb p g δ, trig_mono (trig_A_perturb hp hg δ) hD,
    ⟨max d e, trig_perturb hp hg δ⟩, hδ, hupper, hlower⟩

end Periodic.Upper
