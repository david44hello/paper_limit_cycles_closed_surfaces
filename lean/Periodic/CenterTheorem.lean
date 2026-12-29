-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.ClockLimit
public import Periodic.PolarGraph
public import Periodic.ScalarInterval
@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Periodic

open Center

/-- The same vector field admits the two families of orbits. The angular
integral is nonsingular at fixed positive ρ, so the small radial parameters
can be chosen after ρ. -/
theorem center_realization (flow : AnalyticODE) : CenterRealization := by
  intro d N A B hN hA hB hpos
  obtain ⟨l,r,hl,hlr,hu,z,hin,hz⟩ := scalar_interval hA hB hN hpos
  obtain ⟨v,hv⟩ := make_tube flow hA hB hu
  let E := terminal v
  have hs : ∀ x ∈ Icc l r, ContDiffAt ℝ 2 E x := fun _ hx => hv.smooth hx
  have he : ContDiffOn ℝ 2 E (Icc l r) := fun x hx => (hs x hx).contDiffWithinAt
  obtain ⟨τ,_,_,_,_,η,hη,hstable⟩ := Tilt.exists_stable_tilt he hl.le hN hin
    (fun i => ⟨(hz i).1, fixed_in_tube hA hB hv (hz i).1 (hz i).2⟩) zero_lt_one
  have hthird : 0 < η / 3 := by positivity
  obtain ⟨κ,hκ',hκ⟩ := ((PeriodExpansion.g_tendsto_C2 hs τ (η/3) hthird).and
    eventually_mem_nhdsWithin).exists
  obtain ⟨ρ,hρ',hρ⟩ := ((clock_limit hv hlr hκ τ (η/3) hthird).and
    eventually_mem_nhdsWithin).exists
  obtain ⟨U,δ,ε,hδ,hε,hcenter,hzero,hreg,hclose⟩ :=
    small_params flow hA hB hv κ τ hρ hthird
  let T := polarTime d A B κ ρ τ U
  have hc : ChartFamily (field d A B κ δ ε ρ τ) l r (T (δ,ε)) :=
    PolarGraph.chart_family hA hB hδ hε hρ κ τ hl (U (δ,ε))
      (fun x hx => (hreg x (Ioo_subset_Icc_self hx)).1)
      (fun x hx => (hreg x (Ioo_subset_Icc_self hx)).2)
  have hmid := hρ' (T 0) (fun x hx => (hzero x hx).2)
    (fun x hx => average_time (hzero x hx).1 d A B κ ρ τ)
  have hlim : C2Close l r (η/3) (PeriodExpansion.g E τ κ) (Tilt.L E τ) := hκ'
  have ht : C2Close l r η (Scaled ρ κ (T (δ,ε))) (Tilt.L E τ) :=
    hclose.trans (hmid.trans hlim (η'' := 2*η/3) (by linarith)) (by linarith)
  exact ⟨_,field_degree hA hB κ δ ε ρ τ,field_reversible d A B κ δ ε ρ τ,hcenter,
    count_levels hρ hκ hc (hstable _ ht)⟩

/-- The Abel lower bound enters only after the finite center construction. -/
theorem center_growth (flow : AnalyticODE) (lu : LuPolynomial) : CenterLower :=
  center_lower lu (center_realization flow)

end Periodic
