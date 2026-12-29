-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
public import Periodic.PolygonFlow
@[expose] public section
noncomputable section
open Real Set Filter Topology

namespace Periodic.PolygonFlow

/-- The displacement at a simple fixed point cannot have a local extremum. -/
private theorem displacement_changes_sign {R : ℝ → ℝ} {x m : ℝ} {s : Set ℝ}
    (hfix : R x = x) (hd : HasDerivAt R m x) (hm : m ≠ 1) (hs : s ∈ 𝓝 x) :
    (∃ a ∈ s, R a < a) ∧ (∃ b ∈ s, b < R b) := by
  have hsub : HasDerivAt (fun z => R z - z) (m - 1) x := hd.sub (hasDerivAt_id' x)
  have hzero : R x - x = 0 := sub_eq_zero.mpr hfix
  constructor
  · by_contra! h
    have hmin : IsLocalMin (fun z => R z - z) x := by
      filter_upwards [hs] with z hz
      exact hzero.le.trans (sub_nonneg.mpr (h z hz))
    exact hm (sub_eq_zero.mp (hmin.hasDerivAt_eq_zero hsub))
  · by_contra! h
    have hmax : IsLocalMax (fun z => R z - z) x := by
      filter_upwards [hs] with z hz
      exact (sub_nonpos.mpr (h z hz)).trans hzero.ge
    exact hm (sub_eq_zero.mp (hmax.hasDerivAt_eq_zero hsub))

/-- Each neighborhood of a simple return contains a simple return of every
sufficiently small perturbation. -/
private theorem persist_in_nhds {k : ℕ} {f : System k} {U : Region k}
    {g : ℝ → System k} {V : ℝ → Region k} {x : ℝ} {s : Set ℝ}
    (hdep : ReturnDependence) (happ : Approaches f U g V)
    (hx : SimpleReturn f U x) (hs : s ∈ 𝓝 x) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∃ y ∈ s, SimpleReturn (g h) (V h) y := by
  obtain ⟨R, hfix, hconn, m, hd, hm⟩ := hx
  obtain ⟨E, hreg, hval, hder⟩ := hdep f U g V happ x R hconn
  -- On one open interval the perturbed maps are defined and their derivatives avoid one.
  have hne := hder.eventually_ne (show deriv R x ≠ 1 by rwa [hd.deriv])
  obtain ⟨_, hh, _, hz, hrect⟩ := eventually_prod_iff.mp (hreg.and hne)
  obtain ⟨l, u, hxI, hI⟩ := (hz.and (hval.and (eventually_mem_set.mpr hs))).exists_Ioo_subset
  obtain ⟨⟨a, ha, haR⟩, ⟨b, hb, hbR⟩⟩ :=
    displacement_changes_sign hfix hd hm (isOpen_Ioo.mem_nhds hxI)
  -- Only the two strict inequalities need pointwise convergence of values.
  have hbelow := (hI ha).2.1.eventually_lt tendsto_const_nhds haR
  have habove := tendsto_const_nhds.eventually_lt (hI hb).2.1 hbR
  filter_upwards [hh, hbelow, habove] with h hsmall hlow hhigh
  have hcont : ContinuousOn (E h) (Ioo l u) := fun z hzI =>
    (hrect hsmall (hI hzI).1).1.2.continuousAt.continuousWithinAt
  obtain ⟨y, hy, hfix'⟩ := isPreconnected_Ioo.intermediate_value₂ ha hb hcont
    continuousOn_id hlow.le hhigh.le
  have hyreg := hrect hsmall (hI hy).1
  refine ⟨y, (hI hy).2.2, E h, hfix', ?_, _, hyreg.1.2.hasDerivAt, hyreg.2⟩
  filter_upwards [isOpen_Ioo.mem_nhds hy] with z hzI
  exact (hrect hsmall (hI hzI).1).1.1

/-- Finitely many distinct simple returns persist in disjoint neighborhoods. -/
theorem persist {k N : ℕ} {f : System k} {U : Region k} {g : ℝ → System k} {V : ℝ → Region k}
    (hdep : ReturnDependence) (happ : Approaches f U g V) (hn : Many (SimpleReturn f U) N) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), Many (SimpleReturn (g h) (V h)) N := by
  obtain ⟨x, hinj, hx⟩ := hn
  obtain ⟨W, hW, hdisj⟩ := (finite_range x).t2_separation
  have hall : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ i, ∃ y ∈ W (x i), SimpleReturn (g h) (V h) y := by
    refine eventually_all.mpr fun i => persist_in_nhds hdep happ (hx i) ?_
    exact (hW (x i)).2.mem_nhds (hW (x i)).1
  filter_upwards [hall] with h hroots
  choose y hy hsimple using hroots
  refine ⟨y, ?_, hsimple⟩
  intro i j hij
  apply hinj
  by_contra hne
  have hd := hdisj (mem_range_self i) (mem_range_self j) hne
  exact disjoint_left.mp hd (hy i) (hij.symm ▸ hy j)

end Periodic.PolygonFlow
