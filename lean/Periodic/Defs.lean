-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
-- version 1.00
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.AffineSpace.Ordered
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.Algebra.Polynomial
@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Periodic

abbrev Scalar := ℝ → ℝ → ℝ
abbrev Plane := ℝ × ℝ
abbrev Field := Plane → Plane

/-- Polynomial expressions in two real arguments. Their respective weights are one and k. -/
inductive Deg (k : ℕ) : ℕ → Scalar → Prop
  | const (c : ℝ) : Deg k 0 (fun _ _ => c)
  | fst : Deg k 1 (fun x _ => x)
  | snd : Deg k k (fun _ y => y)
  | add {d : ℕ} {f g : Scalar} : Deg k d f → Deg k d g → Deg k d (fun x y => f x y + g x y)
  | mul {d e : ℕ} {f g : Scalar} : Deg k d f → Deg k e g → Deg k (d+e) (fun x y => f x y * g x y)
  | mono {d e : ℕ} {f : Scalar} : Deg k d f → d ≤ e → Deg k e f

/-- A real trigonometric polynomial, written as a polynomial in cosine and sine. -/
def Trig (d : ℕ) (g : ℝ → ℝ) : Prop :=
  ∃ f : Scalar, Deg 1 d f ∧ ∀ t, g t = f (cos t) (sin t)

def Poly (d : ℕ) (g : ℝ → ℝ) : Prop :=
  ∃ p : Polynomial ℝ, p.natDegree ≤ d ∧ ∀ x, g x = p.eval x

def FieldDeg (d : ℕ) (V : Field) : Prop :=
  Deg 1 d (fun x y => (V (x,y)).1) ∧ Deg 1 d (fun x y => (V (x,y)).2)

def growth (c : ℝ) (d : ℕ) : ℝ :=
  (d : ℝ) ^ (c * √(log (log (d : ℝ))))

def abel (A B : ℝ → ℝ) : Scalar := fun t u => A t * u^3 + B t * u^2

def scale (ε x y : ℝ) : ℝ := (x^2 + y^2 - 1) / ε

def rigid (R : Scalar) : Field :=
  fun z => (-z.2 + z.1 * R z.1 z.2, z.1 + z.2 * R z.1 z.2)

def reversible (V : Field) : Prop :=
  ∀ x y, V (x,-y) = (-(V (x,y)).1, (V (x,y)).2)

/-- Every finite selection is counted by distinct indices. -/
def Many {α : Type*} (p : α → Prop) (N : ℕ) : Prop :=
  ∃ f : Fin N → α, Function.Injective f ∧ ∀ i, p (f i)

/-- The number of objects, allowing an infinite count. -/
def count {α : Type*} (p : α → Prop) : ℕ∞ :=
  ⨆ N : ℕ, ⨆ _ : Many p N, (N : ℕ∞)

def turn : ℝ := 2 * π

def Solves (f : Scalar) (a b : ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc a b, HasDerivAt u (f t (u t)) t

def Ends (f : Scalar) (T x y : ℝ) : Prop :=
  ∃ u, Solves f 0 T u ∧ u 0 = x ∧ u T = y

def Isolated (s : ℝ → Prop) (x : ℝ) : Prop :=
  s x ∧ ∀ᶠ y in 𝓝[≠] x, ¬s y

def Fixed (f : Scalar) (T x : ℝ) : Prop := Ends f T x x

/-- A simple fixed point of the local return map. -/
def Simple (f : Scalar) (T x : ℝ) : Prop :=
  Fixed f T x ∧ ∃ R : ℝ → ℝ, R x = x ∧ (∀ᶠ y in 𝓝 x, Ends f T y (R y)) ∧
    ∃ m : ℝ, HasDerivAt R m x ∧ m ≠ 1

def PositiveGraph (f : Scalar) (T : ℝ) (u : ℝ → ℝ) : Prop :=
  Solves f 0 T u ∧ u T = u 0 ∧ (∀ t ∈ Icc 0 T, 0 < u t) ∧ Simple f T (u 0)

def ManyPositive (f : Scalar) (T : ℝ) (N : ℕ) : Prop :=
  ∃ u : Fin N → ℝ → ℝ, Function.Injective (fun i => u i 0) ∧ ∀ i, PositiveGraph f T (u i)

def scalarEq (n : ℕ) (a : Fin (n+1) → ℝ → ℝ) : Scalar :=
  fun t x => ∑ j, a j t * x ^ j.val

def TrigEquation (n d : ℕ) (f : Scalar) : Prop :=
  ∃ a, (∀ j, Trig d (a j)) ∧ f = scalarEq n a

def PiecewiseClosed {k : ℕ} (P B : Fin k → Scalar) (x : ℝ) : Prop :=
  ∃ (v : ℕ → ℝ) (u : Fin k → ℝ → ℝ), v 0 = x ∧ v k = x ∧
    ∀ i : Fin k, u i 0 = v i.val ∧ u i 1 = v (i.val + 1) ∧
      (∀ t ∈ Icc (0:ℝ) 1, B i t (u i t) ≠ 0) ∧
      Solves (fun t z => P i t z / B i t z) 0 1 (u i)

def IsPath (V : Field) (γ : ℝ → Plane) : Prop :=
  ∀ t, HasDerivAt γ (V (γ t)) t

def LeastPeriod (γ : ℝ → Plane) (T : ℝ) : Prop :=
  0 < T ∧ Function.Periodic γ T ∧ ∀ s ∈ Ioo 0 T, γ s ≠ γ 0

def OrbitAt (V : Field) (p : Plane) (T : ℝ) (S : Set Plane) : Prop :=
  ∃ γ, IsPath V γ ∧ γ 0 = p ∧ LeastPeriod γ T ∧ range γ = S

def Orbit (V : Field) (S : Set Plane) : Prop := ∃ p T, OrbitAt V p T S

def LimitCycle (V : Field) (S : Set Plane) : Prop :=
  Orbit V S ∧ ∃ U, IsOpen U ∧ S ⊆ U ∧ ∀ S', Orbit V S' → S' ⊆ U → S' = S

def divergence (V : Field) (p : Plane) : ℝ :=
  deriv (fun x => (V (x,p.2)).1) p.1 + deriv (fun y => (V (p.1,y)).2) p.2

/-- The nontrivial Floquet multiplier is the exponential of the divergence integral. -/
def Hyperbolic (V : Field) (T : ℝ) (S : Set Plane) : Prop :=
  LimitCycle V S ∧ ∃ γ, IsPath V γ ∧ LeastPeriod γ T ∧ range γ = S ∧
    (∫ t in (0:ℝ)..T, divergence V (γ t)) ≠ 0

def radial (r : ℝ → ℝ) (t : ℝ) : Plane := (r t * cos t, r t * sin t)

def Nested (V : Field) (N : ℕ) (l h : ℝ) : Prop :=
  ∃ r : Fin N → ℝ → ℝ, (∀ i, Continuous (r i) ∧ Function.Periodic (r i) turn ∧
    (∀ t, r i t ∈ Ioo l h) ∧ Hyperbolic V turn (range (radial (r i)))) ∧
    ∀ i j, i < j → ∀ t, r i t < r j t

def PlanarNumber (D : ℕ) : ℕ∞ := ⨆ V : Field, ⨆ _ : FieldDeg D V, count (LimitCycle V)

def RigidNumber (D : ℕ) : ℕ∞ :=
  ⨆ R : Scalar, ⨆ _ : Deg 1 (D-1) R ∧ FieldDeg D (rigid R), count (LimitCycle (rigid R))

def CenterAtZero (V : Field) : Prop :=
  V 0 = 0 ∧ ∀ p : Plane, p ≠ 0 → ∃ T S, OrbitAt V p T S

def Transverse (V : Field) (q : ℝ → Plane) (x : ℝ) : Prop :=
  ContDiffAt ℝ 2 q x ∧
  (deriv q x).1 * (V (q x)).2 - (deriv q x).2 * (V (q x)).1 ≠ 0

def PeriodChart (V : Field) (q : ℝ → Plane) (T : ℝ → ℝ) (x : ℝ) (S : Set Plane) : Prop :=
  Transverse V q x ∧ ContDiffAt ℝ 2 T x ∧ OrbitAt V (q x) (T x) S ∧
    ∀ᶠ y in 𝓝 x, ∃ S', OrbitAt V (q y) (T y) S'

def RegularAt (V : Field) (t : ℝ) (S : Set Plane) : Prop :=
  ∃ q T x, PeriodChart V q T x S ∧ T x = t ∧ deriv T x ≠ 0

def Critical (V : Field) (S : Set Plane) : Prop :=
  ∃ q T x, PeriodChart V q T x S ∧ deriv T x = 0 ∧ deriv (deriv T) x ≠ 0

/-- Uniform finiteness, the only application of Theorem 1.1 of
*Uniform bounds for planar polynomial limit cycles*. -/
def UniformFiniteness : Prop :=
  ∀ D : ℕ, 1 ≤ D → ∃ B : ℕ, ∀ V : Field, FieldDeg D V → count (LimitCycle V) ≤ B

inductive Kernel
  | reciprocal
  | radical

def Kernel.eval (K : Kernel) (z h : ℝ) : ℝ :=
  match K with
  | .reciprocal => 1 / (z+h)
  | .radical => √(z+h^2) - h

/-- A letter of the words in Lu, equations (3.3) and (3.4). -/
structure Letter where
  a : ℝ
  Q : Polynomial ℝ
  step : ℝ → ℝ

def Letter.Valid (K : Kernel) (m : ℕ) (p : Letter) : Prop :=
  0 < p.a ∧ 0 < p.Q.natDegree ∧ Even p.Q.natDegree ∧ p.Q.natDegree ≤ m ∧
  (∀ s, 0 ≤ p.Q.eval s) ∧
  ∀ z : ℝ, 0 < z → 0 < p.step z ∧ ∃ Z : ℝ → ℝ,
    Tendsto Z atBot (𝓝 z) ∧ Tendsto Z atTop (𝓝 (p.step z)) ∧
    ∀ s, 0 < Z s ∧ HasDerivAt Z (p.a * K.eval (Z s) (p.Q.eval s)) s

def word (w : List Letter) (z : ℝ) : ℝ := w.foldl (fun x p => p.step x) z

def Cross (F G : ℝ → ℝ) (x : ℝ) : Prop :=
  0 < x ∧ F x = G x ∧ ∃ s : ℝ, HasDerivAt (fun y => F y - G y) s x ∧ s ≠ 0

def Words (K : Kernel) (n m : ℕ) (F G : List Letter) : Prop :=
  2 ≤ m ∧ 1 ≤ F.length + G.length ∧ (∀ p ∈ F ++ G, Letter.Valid K m p) ∧
  Many (Cross (word F) (word G)) (2^n - 1)

/-- Lu, Lemma 3.3. The cost here uses the maximum of the two lengths. -/
def LuWords : Prop :=
  ∀ K : Kernel, ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∃ (m : ℕ) (F G : List Letter), Words K n m F G ∧
      log ((max F.length G.length * m : ℕ) : ℝ) ≤ C * n / √(log n)

/-- The positive branch of Lu, Theorem 1.3, specialized to f(t) = t - 1/2. -/
def LuPolynomial : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop, ∃ (B : ℝ → ℝ) (N : ℕ),
    Poly d B ∧ growth c d < N ∧ ManyPositive (abel (fun t => t - 1/2) B) 1 N

def RigidRealization : Prop :=
  ∀ (n d : ℕ) (f : Scalar), TrigEquation n d f →
    ∀ N, Many (Isolated (Fixed f turn)) N →
    ∀ l h : ℝ, 0 ≤ l → l < 1 → 1 < h →
      ∃ R : Scalar, Deg 1 (d+2*n) R ∧ FieldDeg (d+2*n+1) (rigid R) ∧ Nested (rigid R) N l h

def RigidComparison : Prop :=
  ∀ (n d : ℕ) (f : Scalar), TrigEquation n d f →
    count (Isolated (Fixed f turn)) ≤ RigidNumber (d+2*n+1)

def PolygonComparison : Prop :=
  ∀ (k p b : ℕ), 3 ≤ k → ∀ P B : Fin k → Scalar,
    (∀ i, Deg k p (P i)) → (∀ i, Deg k b (B i)) →
    count (Isolated (PiecewiseClosed P B)) ≤ PlanarNumber (k-1+b+max p (k-1+b)) ∧
    ((∀ i, ∀ t ∈ Icc (0:ℝ) 1, ∀ x, 0 < B i t x) →
      count (Isolated (PiecewiseClosed P B)) ≤ PlanarNumber (k-1+max p (k-1+b)))

def BothSigns (g : ℝ → ℝ) : Prop := (∃ t, g t < 0) ∧ (∃ t, 0 < g t)

def WithCubic (g : ℝ → ℝ) (d N : ℕ) : Prop :=
  ∃ B, Trig d B ∧ (∫ t in (0:ℝ)..turn, B t) = 0 ∧ ManyPositive (abel g B) turn N

def WithQuadratic (g : ℝ → ℝ) (d N : ℕ) : Prop :=
  ∃ A P, Trig d A ∧ (∃ e, Trig e P) ∧ (∀ t, 0 < P t) ∧
    PositiveGraph (abel A g) turn (fun t => 1 / P t) ∧
    ∃ u : Fin N → ℝ → ℝ, Function.Injective (fun i => u i 0) ∧
      ∀ i, PositiveGraph (abel A g) turn (u i) ∧ ∀ t ∈ Icc 0 turn, u i t < 1 / P t

def TrigLower : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (g : ℝ → ℝ), (∃ e, Trig e g) → BothSigns g →
    ∀ᶠ d : ℕ in atTop, Trig d g ∧
      (∃ N : ℕ, growth c d < N ∧ WithCubic g d N) ∧
      (∃ N : ℕ, growth c d < N ∧ WithQuadratic g d N)

def RigidLower : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ D : ℕ in atTop, ∃ N : ℕ, growth c D < N ∧
    (N : ℕ∞) ≤ RigidNumber D ∧ ∀ l h : ℝ, 0 ≤ l → l < 1 → 1 < h →
      ∃ R, Deg 1 (D-1) R ∧ FieldDeg D (rigid R) ∧ Nested (rigid R) N l h

def CenterRealization : Prop :=
  ∀ (d N : ℕ) (A B : ℝ → ℝ), 2 ≤ N → Poly d A → Poly d B →
    ManyPositive (abel A B) 1 N → ∃ V, FieldDeg (3*d+19) V ∧ reversible V ∧
    CenterAtZero V ∧ (∃ t > 0, Many (RegularAt V t) N) ∧ Many (Critical V) (N-1)

def CenterLower : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ D : ℕ in atTop, ∃ (V : Field) (N : ℕ),
    FieldDeg D V ∧ reversible V ∧ CenterAtZero V ∧ growth c D < N ∧ Many (Critical V) N

namespace MixedExample
def Piece (n d : ℕ) (a b : ℝ) (f : Scalar) : Prop :=
  (∃ c, (∀ j, Poly d (c j)) ∧ f = scalarEq n c) ∨
    (TrigEquation n d f ∧ b - a < 2 * π)
end MixedExample

end Periodic
