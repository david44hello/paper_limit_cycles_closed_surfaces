-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Shot
@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Periodic

open MeasureTheory
namespace Shooting

/-- State derivatives up through order two. -/
def stateJet (f : Scalar) (j : Fin 3) (s z : ℝ) := iteratedDeriv j.val (f s) z

def Regular (f : Scalar) : Prop :=
  (∀ s, ContDiffOn ℝ 2 (f s) (Ioi 0)) ∧
  ∀ j : Fin 3, ContinuousOn (Function.uncurry (stateJet f j)) (univ ×ˢ Ioi 0)

def BoundedJets (f : Family) (l r : ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → a ≤ b → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ N in atTop, ∀ s ∈ Icc (l N) (r N), ∀ z ∈ Icc a b, ∀ j : Fin 3,
      |stateJet (f N) j s z| ≤ C/(1+s^2)

def LimitBounds (g : Scalar) : Prop :=
  ∀ a b : ℝ, 0 < a → a ≤ b → ∃ C : ℝ, 0 < C ∧
    ∀ s, ∀ z ∈ Icc a b, ∀ j : Fin 3, |stateJet g j s z| ≤ C/(1+s^2)

def FromInfinity (f : Scalar) (map : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, 0 < x → 0 < map x ∧ ∃ X : ℝ → ℝ,
    Tendsto X atBot (𝓝 x) ∧ Tendsto X atTop (𝓝 (map x)) ∧
    ∀ s, 0 < X s ∧ HasDerivAt X (f s (X s)) s

variable {f : Family} {g : Scalar} {l r : ℝ → ℝ}

theorem limit_bounds (hl : Tendsto l atTop atBot) (hr : Tendsto r atTop atTop)
    (hb : BoundedJets f l r)
    (h : ∀ s, ∀ z > 0, ∀ j, Tendsto (fun N => stateJet (f N) j s z) atTop
      (𝓝 (stateJet g j s z))) : LimitBounds g := by
  intro a b ha hab
  obtain ⟨C,hC,hbound⟩ := hb a b ha hab
  refine ⟨C,hC,fun s z hz j => le_of_tendsto (h s z (ha.trans_le hz.1) j).abs ?_⟩
  filter_upwards [hbound,hl.eventually (eventually_le_atBot s),hr.eventually_ge_atTop s]
    with N hN h₁ h₂
  exact hN s ⟨h₁,h₂⟩ z hz j

end Shooting

end Periodic
