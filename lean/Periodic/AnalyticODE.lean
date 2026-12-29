-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.AbelUniqueness
@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Periodic

abbrev TwoParameters := Plane → Scalar
abbrev FamilyPath := Plane → ℝ → ℝ → ℝ

def jointField (f : TwoParameters) (z : Plane × Plane) := f z.1 z.2.1 z.2.2
def jointPath (U : FamilyPath) (z : (Plane × ℝ) × ℝ) := U z.1.1 z.1.2 z.2

/-- Analytic scalar initial-value theorem along a compact solution.
The parameter p is a pair of reals. The initial scalar is the second
input of U, and the last argument is time. -/
def AnalyticODE : Prop :=
  ∀ (f : TwoParameters) (a b : ℝ), a < b → ∃ U : FamilyPath, ∀ u : ℝ → ℝ,
    Solves (f 0) a b u →
    (∀ t ∈ Icc a b, AnalyticAt ℝ (jointField f) (0,t,u t)) →
    EqOn (U 0 (u a)) u (Icc a b) ∧
    (∀ t ∈ Icc a b, AnalyticAt ℝ (jointPath U) ((0,u a),t)) ∧
    ∀ᶠ z : Plane × ℝ in 𝓝 (0,u a),
      U z.1 z.2 a = z.2 ∧ Solves (f z.1) a b (U z.1 z.2)

/-- Derivative of the terminal value with respect to a constant forcing. -/
def ForcingFormula : Prop :=
  ∀ (f : Scalar) (a b x : ℝ) (w : ℝ → ℝ → ℝ), a < b →
    (∀ t ∈ Icc a b, AnalyticAt ℝ (Function.uncurry f) (t, w 0 t)) →
    (∀ t ∈ Icc a b, AnalyticAt ℝ (Function.uncurry w) (0,t)) →
    (∀ᶠ p : ℝ in 𝓝 0, w p a = x ∧ Solves (fun s y => f s y + p) a b (w p)) →
    deriv (fun p => w p b) 0 =
      ∫ t in a..b, exp (∫ s in t..b, deriv (f s) (w 0 s))

end Periodic
