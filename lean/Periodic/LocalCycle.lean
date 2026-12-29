-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Transversal
@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Periodic

open PolygonFlow

/-- A return with positive derivative unequal to one. -/
def SimpleSection : Prop :=
  ∀ (V : Field) (q : ℝ → Plane) (J : Set ℝ) (x : ℝ) (R : ℝ → ℝ) (m : ℝ) (S : Set Plane),
    ContDiff ℝ 1 V → IsOpen J → x ∈ J → InjOn q J → Transverse V q x →
    R x = x → HasDerivAt R m x → 0 < m → m ≠ 1 →
    (∀ᶠ y in 𝓝 x, ∃ A, Passage V (q y) (q (R y)) (q '' J) A) →
    Passage V (q x) (q x) (q '' J) S → LimitCycle V S

def SectionHit : Prop :=
  ∀ (V : Field) (q : ℝ → Plane) (x : ℝ) (γ : ℝ → Plane), ContDiff ℝ 1 V →
    Transverse V q x → IsPath V γ → (∃ t, γ t = q x) →
    ∀ J ∈ 𝓝 x, ∀ᶠ p in 𝓝 (γ 0), ∀ η, IsPath V η → η 0 = p → ∃ t, η t ∈ q '' J

end Periodic
