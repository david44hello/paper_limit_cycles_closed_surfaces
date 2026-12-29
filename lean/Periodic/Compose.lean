-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
@[expose] public section
noncomputable section
open Set Filter Topology

namespace Periodic.Compose

/-- A positive C¹ limit with uniform convergence of values and derivatives on each
compact interval of positive inputs. -/
structure Approx (f : ℝ → ℝ) (F : ℝ → ℝ → ℝ) : Prop where
  pos : ∀ x, 0 < x → 0 < f x
  diff : DifferentiableOn ℝ f (Ioi 0)
  cont : ContinuousOn (deriv f) (Ioi 0)
  localDiff : ∀ a b : ℝ, 0 < a → a < b → ∀ᶠ N in atTop, DifferentiableOn ℝ (F N) (Icc a b)
  val : ∀ a b : ℝ, 0 < a → a < b → TendstoUniformlyOn F f atTop (Icc a b)
  der : ∀ a b : ℝ, 0 < a → a < b →
    TendstoUniformlyOn (fun N => deriv (F N)) (deriv f) atTop (Icc a b)

namespace Approx

variable {f g : ℝ → ℝ} {F G : ℝ → ℝ → ℝ}

/-- Compactness turns a bound valid near each positive input for all sufficiently
large parameters into a bound with one threshold for the whole interval. -/
private theorem eventuallyOn_iff {P : ℝ → ℝ → Prop} :
    (∀ a b : ℝ, 0 < a → a < b → ∀ᶠ N in atTop, ∀ y ∈ Icc a b, P N y) ↔
    ∀ x : ℝ, 0 < x → ∀ᶠ z : ℝ × ℝ in atTop ×ˢ 𝓝 x, P z.1 z.2 := by
  constructor
  · intro h x hx
    obtain ⟨a, ha, hax⟩ := exists_between hx
    obtain ⟨b, hxb⟩ := exists_gt x
    have hmem := eventually_mem_set.mpr (Icc_mem_nhds hax hxb)
    exact ((h a b ha (hax.trans hxb)).prod_mk hmem).mono fun z hz => hz.1 z.2 hz.2
  · intro h a b ha _
    have hnear : ∀ᶠ z : ℝ × ℝ in atTop ×ˢ 𝓝ˢ (Icc a b), P z.1 z.2 :=
      isCompact_Icc.mem_prod_nhdsSet_of_forall fun x hx => h x (ha.trans_le hx.1)
    exact hnear.curry.mono fun _ hN => hN.self_of_nhdsSet

/-- For a continuous limit, compact uniform convergence is equivalent to convergence
as the parameter tends to infinity and the input tends to any positive point. -/
private theorem uniformOn_iff (hc : ContinuousOn f (Ioi 0)) :
    (∀ a b : ℝ, 0 < a → a < b → TendstoUniformlyOn F f atTop (Icc a b)) ↔
    ∀ x : ℝ, 0 < x →
      Tendsto (fun z : ℝ × ℝ => F z.1 z.2) (atTop ×ˢ 𝓝 x) (𝓝 (f x)) := by
  constructor
  · intro h x hx
    refine ((hc.continuousAt (Ioi_mem_nhds hx)).tendsto.comp tendsto_snd).congr_uniformity ?_
    intro u hu
    exact (eventuallyOn_iff (P := fun N y => (f y, F N y) ∈ u)).mp
      (fun a b ha hab => h a b ha hab u hu) x hx
  · intro h a b ha hab u hu
    refine (eventuallyOn_iff (P := fun N y => (f y, F N y) ∈ u)).mpr ?_ a b ha hab
    intro x hx
    have hf := (hc.continuousAt (Ioi_mem_nhds hx)).tendsto.comp
      (tendsto_snd (f := (atTop : Filter ℝ)))
    exact (hf.prodMk_nhds (h x hx)).mono_right (nhds_le_uniformity _) hu

/-- Keep the same parameter for the next map, with the approximating value as input. -/
private theorem tendsto_input (h : Approx f F) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun z : ℝ × ℝ => (z.1, F z.1 z.2)) (atTop ×ˢ 𝓝 x) (atTop ×ˢ 𝓝 (f x)) :=
  tendsto_fst.prodMk ((uniformOn_iff h.diff.continuousOn).mp h.val x hx)

/-- Any property eventually valid on every compact positive interval holds
uniformly at the intermediate values of this approximation. -/
theorem through (h : Approx f F) {P : ℝ → ℝ → Prop}
    (hP : ∀ a b : ℝ, 0 < a → a < b → ∀ᶠ N in atTop, ∀ x ∈ Icc a b, P N x) :
    ∀ a b : ℝ, 0 < a → a < b → ∀ᶠ N in atTop, ∀ x ∈ Icc a b, P N (F N x) :=
  (eventuallyOn_iff (P := fun N x => P N (F N x))).mpr fun x hx =>
    (h.tendsto_input hx).eventually (eventuallyOn_iff.mp hP (f x) (h.pos x hx))

/-- Use the interior of a larger interval so that the ordinary chain rule also
applies at the endpoints of the interval of interest. -/
private theorem eventually_differentiableAt (h : Approx f F) {x : ℝ} (hx : 0 < x) :
    ∀ᶠ z : ℝ × ℝ in atTop ×ˢ 𝓝 x, DifferentiableAt ℝ (F z.1) z.2 := by
  obtain ⟨a, ha, hax⟩ := exists_between hx
  obtain ⟨b, hxb⟩ := exists_gt x
  have hmem := eventually_mem_set.mpr (Ioo_mem_nhds hax hxb)
  filter_upwards [(h.localDiff a b ha (hax.trans hxb)).prod_mk hmem] with z hz
  exact hz.1.differentiableAt (Icc_mem_nhds hz.2.1 hz.2.2)

/-- Composition preserves C¹ approximation on compact positive intervals. -/
theorem comp (hg : Approx g G) (hf : Approx f F) :
    Approx (g ∘ f) (fun N => G N ∘ F N) := by
  have hm : MapsTo f (Ioi 0) (Ioi 0) := fun x hx => hf.pos x hx
  have hd := hg.diff.comp hf.diff hm
  have chain (x : ℝ) (hx : 0 < x) :
      deriv (g ∘ f) x = deriv g (f x) * deriv f x :=
    deriv_comp x (hg.diff.differentiableAt (Ioi_mem_nhds (hf.pos x hx)))
      (hf.diff.differentiableAt (Ioi_mem_nhds hx))
  have hc : ContinuousOn (deriv (g ∘ f)) (Ioi 0) :=
    ((hg.cont.comp hf.diff.continuousOn hm).mul hf.cont).congr fun x hx => chain x hx
  have factors (x : ℝ) (hx : 0 < x) :
      ∀ᶠ z : ℝ × ℝ in atTop ×ˢ 𝓝 x,
        DifferentiableAt ℝ (G z.1) (F z.1 z.2) ∧ DifferentiableAt ℝ (F z.1) z.2 :=
    ((hf.tendsto_input hx).eventually (hg.eventually_differentiableAt (hf.pos x hx))).and
      (hf.eventually_differentiableAt hx)
  refine ⟨fun x hx => hg.pos _ (hf.pos x hx), hd, hc, ?_, ?_, ?_⟩
  · intro a b ha hab
    have hboth := (eventuallyOn_iff (P := fun N y =>
      DifferentiableAt ℝ (G N) (F N y) ∧ DifferentiableAt ℝ (F N) y)).mpr factors
    filter_upwards [hboth a b ha hab] with N hN x hx
    exact ((hN x hx).1.comp x (hN x hx).2).differentiableWithinAt
  · refine (uniformOn_iff hd.continuousOn).mpr fun x hx => ?_
    exact ((uniformOn_iff hg.diff.continuousOn).mp hg.val _ (hf.pos x hx)).comp
      (hf.tendsto_input hx)
  · refine (uniformOn_iff hc).mpr fun x hx => ?_
    rw [chain x hx]
    have houter := ((uniformOn_iff hg.cont).mp hg.der _ (hf.pos x hx)).comp
      (hf.tendsto_input hx)
    have hinner := (uniformOn_iff hf.cont).mp hf.der x hx
    refine (houter.mul hinner).congr' ?_
    filter_upwards [factors x hx] with z hz
    exact (deriv_comp z.2 hz.1 hz.2).symm

/-- The empty composition is the constant family of identity maps. -/
theorem id : Approx (_root_.id : ℝ → ℝ) (fun _ => _root_.id) where
  pos _ hx := hx
  diff := differentiable_id.differentiableOn
  cont := by rw [deriv_id']; exact continuousOn_const
  localDiff _ _ _ _ := Eventually.of_forall fun _ => differentiable_id.differentiableOn
  val _ _ _ _ _ hu := Eventually.of_forall fun _ _ _ => refl_mem_uniformity hu
  der _ _ _ _ _ hu := Eventually.of_forall fun _ _ _ => refl_mem_uniformity hu

end Approx
end Periodic.Compose
