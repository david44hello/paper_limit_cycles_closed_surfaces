-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.AnalyticODE
@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Periodic

def AutonomousTube : Prop :=
  ∀ {U : Set (Fin 4 → ℝ)} (_hU : IsOpen U)
    {v : (Fin 4 → ℝ) → (Fin 4 → ℝ)} (_hv : AnalyticOnNhd ℝ v U) {T : ℝ} (_hT : 0 ≤ T)
    {γ : ℝ → (Fin 4 → ℝ)} (_hγ_cont : ContinuousOn γ (Icc 0 T))
    (_hγ_mem : ∀ t ∈ Icc 0 T, γ t ∈ U)
    (_hγ_ode : ∀ t ∈ Icc 0 T, HasDerivWithinAt γ (v (γ t)) (Icc 0 T) t),
    ∃ V : Set (Fin 4 → ℝ), ∃ ε > 0, ∃ Φ : (Fin 4 → ℝ) × ℝ → (Fin 4 → ℝ),
      IsOpen V ∧ γ 0 ∈ V ∧ V ⊆ U ∧
      AnalyticOnNhd ℝ Φ (V ×ˢ Ioo (-ε) (T + ε)) ∧
      (∀ x ∈ V, Φ (x, 0) = x) ∧
      EqOn (fun t ↦ Φ (γ 0, t)) γ (Icc 0 T) ∧
      (∀ x ∈ V, ∀ t ∈ Ioo (-ε) (T + ε),
        Φ (x, t) ∈ U ∧ HasDerivAt (fun s ↦ Φ (x, s)) (v (Φ (x, t))) t) ∧
      (∀ x ∈ V, ∀ s ∈ Ico 0 (T + ε), ∀ σ : ℝ → (Fin 4 → ℝ),
        ContinuousOn σ (Icc 0 s) → (∀ r ∈ Icc 0 s, σ r ∈ U) →
        (∀ r ∈ Icc 0 s, HasDerivWithinAt σ (v (σ r)) (Icc 0 s) r) →
        σ 0 = x → EqOn σ (fun r ↦ Φ (x, r)) (Icc 0 s))

end Periodic
