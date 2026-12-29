-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.PathTube
public import Periodic.Leg
public import Periodic.Tracking
public import Periodic.InfinitePath
public import Periodic.CompactDerivative
@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Periodic

open Stability

namespace PolygonFlow

theorem one_leg (variation : FirstVariation) : LegDependence := by
  intro k f U g V happ i u hu hv E R
  obtain ⟨hready,r,M,hr,_,ht,he,he'⟩ := path_tube happ i hu hv
  have tube := ht.mono fun _ h => And.intro h.1 hready
  have hd := variation _ _ _ zero_lt_one u hready
  obtain ⟨hsolve,hlim,hder⟩ := tracking (f := fun p => g p i) (a := fun _ => 0)
    (b := fun _ => 1) variation hr tube tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds he he'
  refine ⟨ready_unique zero_lt_one hready,hd.differentiableAt,?_,hlim,?_⟩
  · have hfst : Tendsto Prod.fst (𝓝[>] (0:ℝ) ×ˢ 𝓝 (u 0)) (𝓝[>] (0:ℝ)) := tendsto_fst
    filter_upwards [hsolve,hfst.eventually ht] with z hz htz
    obtain ⟨v,hv,h0,h1,hclose,hD⟩ := hz
    exact ⟨hD.differentiableAt,v,h0,h1,fun t h => htz.2 t h _ (hclose t h).le,hv.1⟩
  · rw [show deriv R (u 0) = _ from hd.deriv]
    exact hder

end PolygonFlow

namespace Shooting

theorem joint_dependence (variation : FirstVariation) {f : Family} {g : Scalar}
    {l r map : ℝ → ℝ} (hl : Tendsto l atTop atBot) (hr : Tendsto r atTop atTop)
    (hf : ∀ᶠ N in atTop, Regular (f N)) (hg : Regular g)
    (hb : BoundedJets f l r) (hd : LimitBounds g)
    (h : ∀ s, ∀ z > 0, ∀ j, Tendsto (fun N => stateJet (f N) j s z) atTop
      (𝓝 (stateJet g j s z))) (hpath : FromInfinity g map) :
    ∃ F : Scalar, Compose.Approx map F ∧ OnCompacts fun N x =>
      ∃ E : ℝ, ArcScale.Path (f N) (l N) (r N) x (F N x) E ∧ HasDerivAt (F N) (exp E) x := by
  let F := fun N => terminalMap (f N) (l N) (r N)
  let P := fun N x =>
    ∃ E : ℝ, ArcScale.Path (f N) (l N) (r N) x (F N x) E ∧ HasDerivAt (F N) (exp E) x
  have loc (x : ℝ) (hx : 0 < x) : ∃ D : ℝ,
      Tendsto (fun p : Plane => F p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (map x)) ∧
      Tendsto (fun p : Plane => deriv (F p.1) p.2) (atTop ×ˢ 𝓝 x) (𝓝 D) ∧
      ∀ᶠ p : Plane in atTop ×ˢ 𝓝 x, P p.1 p.2 := by
    obtain ⟨hy,u,h₀,h₁,hu⟩ := hpath x hx
    obtain ⟨R,M,K,hR,hmargin,htube,he,he',D,hD⟩ :=
      infinite_tube hl hr hf hg hb hd h hx hy h₀ h₁ hu
    obtain ⟨hne,hlim,hder⟩ := tracking variation hR htube (h₀.comp hl) (h₁.comp hr) hD he he'
    refine ⟨_,hlim,hder,?_⟩
    have hfst : Tendsto Prod.fst ((atTop : Filter ℝ) ×ˢ 𝓝 x) atTop := tendsto_fst
    filter_upwards [hne,hfst.eventually htube] with p hp htp
    obtain ⟨v,hv,he₀,he₁,hclose,hdv⟩ := hp
    have hab := htp.1.ab.le
    refine ⟨logDerivative (f p.1) (l p.1) (r p.1) v,⟨v,?_,he₀,he₁,rfl⟩,hdv⟩
    constructor
    · rw [uIcc_of_le hab]
      exact fun t ht => (hv.1 t ht).hasDerivWithinAt
    · rw [uIcc_of_le hab]
      intro t ht
      linarith [(abs_lt.mp (hclose t ht)).1,hmargin t]
    · exact hv.dx_cont.intervalIntegrable_of_Icc hab
  refine ⟨F,compact_derivative (fun x hx => (hpath x hx).1) ?_,?_⟩
  · intro x hx
    obtain ⟨D,hF,hdF,hP⟩ := loc x hx
    refine ⟨D,hF,hdF,?_⟩
    filter_upwards [hP] with p hp
    obtain ⟨_,_,hder⟩ := hp
    exact hder.differentiableAt
  · intro a b ha _
    have hnear : ∀ᶠ p : Plane in atTop ×ˢ 𝓝ˢ (Icc a b), P p.1 p.2 := by
      apply isCompact_Icc.mem_prod_nhdsSet_of_forall
      intro x hx
      obtain ⟨_,_,_,hP⟩ := loc x (ha.trans_le hx.1)
      exact hP
    exact hnear.curry.mono fun _ hN => hN.self_of_nhdsSet

end Shooting

end Periodic
