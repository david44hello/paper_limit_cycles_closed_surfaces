-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Periodic

namespace PolygonFlow

/-- A positive-time passage in the field from one point to another,
with neither endpoint required to be distinct from the other. -/
def Passage (V : Field) (p q : Plane) (U : Set Plane) (S : Set Plane) : Prop :=
  ∃ (T : ℝ) (γ : ℝ → Plane), 0 < T ∧ γ 0 = p ∧ γ T = q ∧
    (∀ t ∈ Icc 0 T, HasDerivWithinAt γ (V (γ t)) (Icc 0 T) t) ∧
    (∀ t ∈ Ioo 0 T, γ t ∉ U) ∧ γ '' Icc 0 T = S

/-- The simple fixed point criterion for the first return to a transversal. -/
def PoincareIsolation : Prop :=
  ∀ (V : Field) (q : ℝ → Plane) (J : Set ℝ) (x : ℝ) (R : ℝ → ℝ) (m : ℝ) (S : Set Plane),
    ContDiff ℝ 1 V → IsOpen J → x ∈ J → InjOn q J → Transverse V q x →
    R x = x → HasDerivAt R m x → m ≠ 1 →
    (∀ᶠ y in 𝓝 x, ∃ A, Passage V (q y) (q (R y)) (q '' J) A) →
    Passage V (q x) (q x) (q '' J) S → LimitCycle V S

/-- A traversal divided into regular pieces, with no intermediate hit of the section. -/
def Traversal {k : ℕ} (V : Field) (p q : Plane) (U : Set Plane) (γ : Fin k → ℝ → Plane) : Prop :=
  (∀ i, ∃ a : ℝ → ℝ, ContinuousOn a (Icc 0 1) ∧
    ∀ t ∈ Icc (0:ℝ) 1, 0 < a t ∧ HasDerivAt (γ i) (a t • V (γ i t)) t) ∧
  (∀ i : Fin k, i.val = 0 → γ i 0 = p) ∧
  (∀ i : Fin k, i.val + 1 = k → γ i 1 = q) ∧
  (∀ i j : Fin k, i.val + 1 = j.val → γ i 1 = γ j 0) ∧
  ∀ i : Fin k, ∀ t ∈ Icc (0:ℝ) 1, γ i t ∈ U →
    (i.val = 0 ∧ t = 0) ∨ (i.val + 1 = k ∧ t = 1)

end PolygonFlow

end Periodic
