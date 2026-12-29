-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Stability
public import Periodic.PolygonFlow
@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Periodic

namespace PolygonFlow
open Stability

def LegDependence : Prop :=
  ∀ {k : ℕ} (f : System k) (U : Region k) (g : ℝ → System k) (V : ℝ → Region k),
    Approaches f U g V → ∀ (i : Fin k) (u : ℝ → ℝ), Solves (f i) 0 1 u →
      (∀ t ∈ Icc (0:ℝ) 1, U i t (u t)) →
      let E := fun h => terminalMap (g h i) 0 1
      let R := terminalMap (f i) 0 1
      R (u 0) = u 1 ∧ DifferentiableAt ℝ R (u 0) ∧
      (∀ᶠ p in 𝓝[>] (0:ℝ) ×ˢ 𝓝 (u 0),
        DifferentiableAt ℝ (E p.1) p.2 ∧ ∃ v : ℝ → ℝ, v 0 = p.2 ∧ v 1 = E p.1 p.2 ∧
          (∀ t ∈ Icc (0:ℝ) 1, V p.1 i t (v t)) ∧ Solves (g p.1 i) 0 1 v) ∧
      Tendsto (fun p : Plane => E p.1 p.2) (𝓝[>] (0:ℝ) ×ˢ 𝓝 (u 0)) (𝓝 (u 1)) ∧
      Tendsto (fun p : Plane => deriv (E p.1) p.2) (𝓝[>] (0:ℝ) ×ˢ 𝓝 (u 0)) (𝓝 (deriv R (u 0)))

end PolygonFlow

end Periodic
