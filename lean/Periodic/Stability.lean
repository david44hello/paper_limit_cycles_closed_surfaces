-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Periodic

namespace Stability
open MeasureTheory

def dx (f : Scalar) (t y : ℝ) : ℝ := deriv (f t) y
def dxx (f : Scalar) (t y : ℝ) : ℝ := deriv (dx f t) y

def Smooth (f : Scalar) (t y : ℝ) : Prop :=
  ContinuousAt (Function.uncurry f) (t,y) ∧
  ContinuousAt (Function.uncurry (dx f)) (t,y) ∧
  ContDiffAt ℝ 2 (f t) y

def Controlled (f : Scalar) (t y K : ℝ) : Prop :=
  Smooth f t y ∧ |dx f t y| ≤ K ∧ |dxx f t y| ≤ K

def Ready (f : Scalar) (a b : ℝ) (u : ℝ → ℝ) : Prop :=
  Solves f a b u ∧ ∀ t ∈ Icc a b,
    ∀ᶠ p : Plane in 𝓝[Icc a b ×ˢ univ] (t,u t), Smooth f p.1 p.2

def logDerivative (f : Scalar) (a b : ℝ) (u : ℝ → ℝ) : ℝ :=
  ∫ t in a..b, dx f t (u t)

def terminalMap (f : Scalar) (a b x : ℝ) : ℝ :=
  Classical.epsilon (fun y => ∃ u, Ready f a b u ∧ u a = x ∧ u b = y)

/-- The scalar first-variation formula along each regular finite path. -/
def FirstVariation : Prop :=
  ∀ (f : Scalar) (a b : ℝ), a < b → ∀ u : ℝ → ℝ, Ready f a b u →
    HasDerivAt (terminalMap f a b) (exp (logDerivative f a b u)) (u a)

def errorSize (f g : Scalar) (a b : ℝ) (u : ℝ → ℝ) : ℝ :=
  ∫ t in a..b, |f t (u t) - g t (u t)|

/-- A bound on an entire tube, including its boundary. -/
structure Tube (f : Scalar) (a b : ℝ) (u K : ℝ → ℝ) (r M : ℝ) : Prop where
  ab : a < b
  rpos : 0 < r
  cont : ContinuousOn u (Icc a b)
  kc : ContinuousOn K (Icc a b)
  kn : ∀ t ∈ Icc a b, 0 ≤ K t
  km : (∫ t in a..b, K t) ≤ M
  bound : ∀ t ∈ Icc a b, ∀ y, |y-u t| ≤ r → Controlled f t y (K t)

def Clamped (f : Scalar) (u : ℝ → ℝ) (r : ℝ) : Scalar :=
  fun t x => f t (max (u t-r) (min x (u t+r)))

def deviation (f g : Scalar) (a b : ℝ) (u : ℝ → ℝ) (x M : ℝ) : ℝ :=
  (|x-u a| + errorSize f g a b u) * exp M

end Stability

end Periodic
