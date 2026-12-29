-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
-- version 1.00

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Challenge declarations (version 1)

*Only Two Closed Surfaces Cap Limit Cycles in Every Compact Analytic Family: the Sphere and the Projective Plane*

Independent formal statement file for Comparator, covering all twenty main declarations:
eight in `SurfaceCycles` (Sections 1–4) and twelve in `Periodic` (Sections 5–7 and
Appendix A). Every proof slot here is intentionally left open for Comparator to match
against `RegistrySolution`.
-/

@[expose] public section

section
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

end

section
open Set Filter Topology
open scoped ContDiff

namespace SurfaceCycles

local instance (priority := high) natAtLeastTwo2 : Nat.AtLeastTwo 2 := ⟨Nat.le_refl 2⟩
local instance (priority := high) realContinuousSMul : ContinuousSMul ℝ ℝ := inferInstance

/-! ## 1. Real analytic manifolds, surfaces, and vector field families (§§2–3) -/

/-- A `d`-dimensional real analytic manifold equipped with a finite real analytic atlas
into `Fin d → ℝ`. -/
structure RealAnalyticManifold (d : ℕ) where
  /-- Underlying point set. -/
  carrier : Type
  /-- Topology on the manifold. -/
  [top : TopologicalSpace carrier]
  /-- Hausdorff separation. -/
  [t2 : T2Space carrier]
  /-- Finite index type for the atlas charts. -/
  idx : Type
  /-- Finiteness of the atlas. -/
  [finIdx : Fintype idx]
  /-- Open chart domains covering `carrier`. -/
  dom : idx → Set carrier
  /-- Open chart targets in `ℝ^d`. -/
  target : idx → Set (Fin d → ℝ)
  /-- Each chart domain is open. -/
  dom_open : ∀ i, IsOpen (dom i)
  /-- Each chart target is open. -/
  target_open : ∀ i, IsOpen (target i)
  /-- The chart domains cover the manifold. -/
  cover : (⋃ i, dom i) = Set.univ
  /-- Forward chart maps into `ℝ^d`. -/
  toFun : idx → carrier → (Fin d → ℝ)
  /-- Inverse chart maps from `ℝ^d`. -/
  invFun : idx → (Fin d → ℝ) → carrier
  /-- Forward chart maps are continuous on their domains. -/
  toFun_cont : ∀ i, ContinuousOn (toFun i) (dom i)
  /-- Inverse chart maps are continuous on their targets. -/
  invFun_cont : ∀ i, ContinuousOn (invFun i) (target i)
  /-- Forward chart maps send `dom i` into `target i`. -/
  mapsTo_toFun : ∀ i, MapsTo (toFun i) (dom i) (target i)
  /-- Inverse chart maps send `target i` into `dom i`. -/
  mapsTo_invFun : ∀ i, MapsTo (invFun i) (target i) (dom i)
  /-- `invFun i` is a left inverse to `toFun i` on `dom i`. -/
  left_inv : ∀ i, LeftInvOn (invFun i) (toFun i) (dom i)
  /-- `invFun i` is a right inverse to `toFun i` on `target i`. -/
  right_inv : ∀ i, RightInvOn (invFun i) (toFun i) (target i)
  /-- Transition maps are real analytic on chart overlaps. -/
  trans_analytic : ∀ i j,
    AnalyticOnNhd ℝ (fun x => toFun j (invFun i x))
      (target i ∩ invFun i ⁻¹' dom j)

attribute [instance] RealAnalyticManifold.top RealAnalyticManifold.t2 RealAnalyticManifold.finIdx

/-- Transition map from chart `i` to chart `j` on a real analytic manifold. -/
def RealAnalyticManifold.trans {d : ℕ} (M : RealAnalyticManifold d) (i j : M.idx)
    (x : Fin d → ℝ) : Fin d → ℝ :=
  M.toFun j (M.invFun i x)

/-- Domain of the transition map from chart `i` to chart `j`. -/
def RealAnalyticManifold.transDom {d : ℕ} (M : RealAnalyticManifold d) (i j : M.idx) :
    Set (Fin d → ℝ) :=
  M.target i ∩ M.invFun i ⁻¹' M.dom j

/-- A `d`-dimensional real analytic manifold is oriented when every chart transition has
strictly positive Jacobian determinant on its overlap. -/
def RealAnalyticManifold.IsOriented {d : ℕ} (M : RealAnalyticManifold d) : Prop :=
  ∀ i j x, x ∈ M.transDom i j →
    0 < LinearMap.det (fderiv ℝ (M.trans i j) x).toLinearMap

/-- A real analytic diffeomorphism between two `d`-dimensional real analytic manifolds. -/
structure RealAnalyticDiffeo {d : ℕ} (M₁ M₂ : RealAnalyticManifold d) where
  /-- Forward map. -/
  toFun : M₁.carrier → M₂.carrier
  /-- Inverse map. -/
  invFun : M₂.carrier → M₁.carrier
  /-- Left inverse identity. -/
  left_inv : Function.LeftInverse invFun toFun
  /-- Right inverse identity. -/
  right_inv : Function.RightInverse invFun toFun
  /-- Continuity of the forward map. -/
  continuous_toFun : Continuous toFun
  /-- Continuity of the inverse map. -/
  continuous_invFun : Continuous invFun
  /-- Local real analyticity of the forward map in every pair of charts. -/
  toFun_analytic : ∀ (i : M₁.idx) (j : M₂.idx),
    AnalyticOnNhd ℝ (fun x => M₂.toFun j (toFun (M₁.invFun i x)))
      (M₁.target i ∩ (fun x => toFun (M₁.invFun i x)) ⁻¹' M₂.dom j)
  /-- Local real analyticity of the inverse map in every pair of charts. -/
  invFun_analytic : ∀ (j : M₂.idx) (i : M₁.idx),
    AnalyticOnNhd ℝ (fun y => M₁.toFun i (invFun (M₂.invFun j y)))
      (M₂.target j ∩ (fun y => invFun (M₂.invFun j y)) ⁻¹' M₁.dom i)

/-- A closed connected real analytic surface is a compact, connected, Hausdorff
2-dimensional real analytic manifold. -/
structure RealAnalyticSurface extends RealAnalyticManifold 2 where
  /-- Compactness of the surface. -/
  [compact : CompactSpace carrier]
  /-- Connectedness of the surface. -/
  [connected : ConnectedSpace carrier]

attribute [instance] RealAnalyticSurface.compact RealAnalyticSurface.connected

/-- A closed connected real analytic surface is orientable if it is real-analytically
diffeomorphic to an oriented real analytic surface. -/
def RealAnalyticSurface.IsOrientable (S : RealAnalyticSurface) : Prop :=
  ∃ S' : RealAnalyticSurface,
    Nonempty (RealAnalyticDiffeo S.toRealAnalyticManifold S'.toRealAnalyticManifold) ∧
    S'.IsOriented

/-- A real analytic tangent vector field on a closed connected real analytic surface `S`. -/
structure AnalyticVectorField (S : RealAnalyticSurface) where
  /-- Local coordinate representation in chart `i`. -/
  localVec : S.idx → (Fin 2 → ℝ) → (Fin 2 → ℝ)
  /-- Real analyticity in every chart. -/
  analytic : ∀ i, AnalyticOnNhd ℝ (localVec i) (S.target i)
  /-- Pushforward compatibility on chart overlaps. -/
  compat : ∀ i j x, x ∈ S.transDom i j →
    localVec j (S.trans i j x) = fderiv ℝ (S.trans i j) x (localVec i x)

/-- A jointly real analytic family of tangent vector fields on `S` parametrized by a
real analytic manifold `P` of dimension `m`. -/
structure AnalyticVectorFieldFamily {m : ℕ} (P : RealAnalyticManifold m)
    (S : RealAnalyticSurface) where
  /-- Local coordinate representation in parameter chart `α` and surface chart `i`. -/
  localVec : P.idx → S.idx → (Fin m → ℝ) × (Fin 2 → ℝ) → (Fin 2 → ℝ)
  /-- Joint real analyticity in `(parameter, surface point)` on every product chart. -/
  analytic : ∀ α i, AnalyticOnNhd ℝ (localVec α i) (P.target α ×ˢ S.target i)
  /-- Independence of the parameter chart on parameter overlaps. -/
  param_compat : ∀ α β i a x, a ∈ P.transDom α β → x ∈ S.target i →
    localVec β i (P.trans α β a, x) = localVec α i (a, x)
  /-- Pushforward compatibility on surface chart overlaps for each parameter value. -/
  surface_compat : ∀ α i j a x, a ∈ P.target α → x ∈ S.transDom i j →
    localVec α j (a, S.trans i j x) = fderiv ℝ (S.trans i j) x (localVec α i (a, x))

/-- Evaluate a real analytic family at a parameter `p : P.carrier` (picking any parameter
chart containing `p`; independent of the choice by `param_compat`). -/
noncomputable def AnalyticVectorFieldFamily.eval {m : ℕ} {P : RealAnalyticManifold m}
    {S : RealAnalyticSurface} (F : AnalyticVectorFieldFamily P S) (p : P.carrier) :
    AnalyticVectorField S :=
  let hcov : ∃ α : P.idx, p ∈ P.dom α := by
    have hp : p ∈ (⋃ α, P.dom α) := by rw [P.cover]; exact Set.mem_univ p
    exact Set.mem_iUnion.mp hp
  let α : P.idx := Classical.choose hcov
  let hα : p ∈ P.dom α := Classical.choose_spec hcov
  { localVec := fun i x => F.localVec α i (P.toFun α p, x)
    analytic := fun i => by
      intro x hx
      have h1 : AnalyticAt ℝ (F.localVec α i) (P.toFun α p, x) :=
        F.analytic α i (P.toFun α p, x) ⟨P.mapsTo_toFun α hα, hx⟩
      have h2 : AnalyticAt ℝ (fun y : Fin 2 → ℝ => (P.toFun α p, y)) x :=
        analyticAt_const.prod analyticAt_id
      exact h1.comp h2
    compat := fun i j x hx =>
      F.surface_compat α i j (P.toFun α p) x (P.mapsTo_toFun α hα) hx }

/-- A vector field is nonsingular when it vanishes nowhere in any chart. -/
def IsNonsingular {S : RealAnalyticSurface} (X : AnalyticVectorField S) : Prop :=
  ∀ i x, x ∈ S.target i → X.localVec i x ≠ 0

/-- An integral curve `γ : ℝ → S.carrier` of an analytic vector field `X`. -/
def IsIntegralCurve {S : RealAnalyticSurface} (X : AnalyticVectorField S)
    (γ : ℝ → S.carrier) : Prop :=
  Continuous γ ∧
    ∀ (t : ℝ) (i : S.idx), γ t ∈ S.dom i →
      HasDerivAt (fun s => S.toFun i (γ s)) (X.localVec i (S.toFun i (γ t))) t

/-- A nonconstant periodic orbit image of `X` on `S`. -/
def IsPeriodicOrbit {S : RealAnalyticSurface} (X : AnalyticVectorField S)
    (O : Set S.carrier) : Prop :=
  ∃ (γ : ℝ → S.carrier) (T : ℝ),
    0 < T ∧ Function.Periodic γ T ∧ (∃ t₁ t₂, γ t₁ ≠ γ t₂) ∧
    IsIntegralCurve X γ ∧ Set.range γ = O

/-- An isolated periodic orbit (limit cycle): a nonconstant periodic orbit possessing an
open neighbourhood containing no other whole periodic orbit of `X`. -/
def IsIsolatedPeriodicOrbit {S : RealAnalyticSurface} (X : AnalyticVectorField S)
    (O : Set S.carrier) : Prop :=
  IsPeriodicOrbit X O ∧
    ∃ W : Set S.carrier, IsOpen W ∧ O ⊆ W ∧
      ∀ O', IsPeriodicOrbit X O' → O' ⊆ W → O' = O

/-- A periodic orbit separates `S` when its complement in `S` is disconnected. -/
def IsSeparatingPeriodicOrbit {S : RealAnalyticSurface} (X : AnalyticVectorField S)
    (O : Set S.carrier) : Prop :=
  IsPeriodicOrbit X O ∧ ¬ IsPreconnected Oᶜ

/-- Determinant of the `2 × 2` matrix with columns `u, v : Fin 2 → ℝ`. -/
def det2 (u v : Fin 2 → ℝ) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- A regular real analytic transverse first-return map `r` for a periodic orbit `O` of `X`:
a regular analytic transverse section `σ` on `(-δ, δ)` and an analytic first-return map `r`
defined on a smaller open interval `(-δ', δ')` (`0 < δ' ≤ δ`) mapping into `(-δ, δ)` (allowing
both attracting and repelling cycles). -/
def HasTransverseFirstReturn {S : RealAnalyticSurface} (X : AnalyticVectorField S)
    (O : Set S.carrier) (r : ℝ → ℝ) (δ : ℝ) : Prop :=
  0 < δ ∧
  ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ δ ∧
  AnalyticOnNhd ℝ r (Ioo (-δ') δ') ∧ r 0 = 0 ∧ deriv r 0 ≠ 0 ∧
  ∃ (i : S.idx) (σ : ℝ → Fin 2 → ℝ) (τ : ℝ → ℝ) (γ : ℝ → ℝ → S.carrier),
    (∀ s ∈ Ioo (-δ) δ, σ s ∈ S.target i) ∧
    AnalyticOnNhd ℝ σ (Ioo (-δ) δ) ∧
    S.invFun i (σ 0) ∈ O ∧
    det2 (deriv σ 0) (X.localVec i (σ 0)) ≠ 0 ∧
    ContinuousOn τ (Ioo (-δ') δ') ∧
    (∀ s ∈ Ioo (-δ') δ', 0 < τ s) ∧
    (∀ s ∈ Ioo (-δ') δ', r s ∈ Ioo (-δ) δ) ∧
    (∀ s ∈ Ioo (-δ') δ',
      IsIntegralCurve X (γ s) ∧
      γ s 0 = S.invFun i (σ s) ∧
      γ s (τ s) = S.invFun i (σ (r s)) ∧
      ∀ t ∈ Ioo 0 (τ s), γ s t ∉ S.invFun i '' (σ '' Ioo (-δ) δ)) ∧
    Function.Periodic (γ 0) (τ 0) ∧
    Set.range (γ 0) = O

/-- A hyperbolic periodic orbit: an isolated periodic orbit admitting a regular analytic
transverse first-return map whose multiplier has absolute value different from `1`
(allowing negative multipliers on nonorientable surfaces). -/
def IsHyperbolicPeriodicOrbit {S : RealAnalyticSurface} (X : AnalyticVectorField S)
    (O : Set S.carrier) : Prop :=
  IsIsolatedPeriodicOrbit X O ∧
    ∃ r δ, HasTransverseFirstReturn X O r δ ∧ |deriv r 0| ≠ 1

/-- The multiplicity of a periodic orbit `O` of `X`: the vanishing order of the
displacement `s ↦ r s - s` of a regular analytic transverse first-return map at `0`
(taking values in `ℕ∞`; equals `⊤` if no finite-order return exists). -/
noncomputable def orbitMultiplicity {S : RealAnalyticSurface} (X : AnalyticVectorField S)
    (O : Set S.carrier) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ r δ, HasTransverseFirstReturn X O r δ ∧
    analyticOrderAt (fun s => r s - s) 0 = k}

/-- Uniform finiteness property for a closed connected real analytic surface `S` (§2):
every jointly real analytic family of vector fields over a compact real analytic parameter
manifold admits a finite family-dependent bound on the number of isolated periodic orbit
images in each member. Uses `Set.encard` so infinite sets never satisfy a finite bound. -/
def HasUniformFiniteness (S : RealAnalyticSurface) : Prop :=
  ∀ (m : ℕ) (P : RealAnalyticManifold m) (_ : CompactSpace P.carrier)
    (F : AnalyticVectorFieldFamily P S),
    ∃ N : ℕ, ∀ p : P.carrier,
      {O : Set S.carrier | IsIsolatedPeriodicOrbit (F.eval p) O}.encard ≤ (N : ℕ∞)

/-! ## 2. Concrete surface carriers and named external inputs for §2 -/

/-- Underlying point set of the unit 2-sphere `S² ⊂ ℝ³`. -/
abbrev Sphere2Carrier : Type :=
  {x : Fin 3 → ℝ // (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 = 1}

/-- Antipodal equivalence relation on `S²`. -/
def antipodalSetoid : Setoid Sphere2Carrier where
  r x y := x.1 = y.1 ∨ x.1 = -y.1
  iseqv :=
    ⟨fun _ => Or.inl rfl,
     fun h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr (by rw [h, neg_neg])),
     fun h₁ h₂ => by
       rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
       · exact Or.inl (h₁.trans h₂)
       · exact Or.inr (h₁.trans h₂)
       · exact Or.inr (h₁.trans (congrArg Neg.neg h₂))
       · exact Or.inl (by rw [h₁, h₂, neg_neg])⟩

/-- Underlying point set of the real projective plane `ℝP² = S² / ±1`. -/
abbrev RP2Carrier : Type := Quotient antipodalSetoid

/-- Underlying point set of the 2-torus `T² = (ℝ / 2πℤ) × (ℝ / 2πℤ)`. -/
abbrev Torus2Carrier : Type :=
  AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)

/-- Free orientation-reversing involution `J(t, x) = (t + π, -x)` on `T²`. -/
noncomputable def kleinInvolution (p : Torus2Carrier) : Torus2Carrier :=
  (p.1 + (Real.pi : AddCircle (2 * Real.pi)), -p.2)

/-- Equivalence relation on `T²` generating the Klein bottle `K = T² / J`. -/
def kleinSetoid : Setoid Torus2Carrier where
  r p q := p = q ∨ p = kleinInvolution q
  iseqv :=
    ⟨fun _ => Or.inl rfl,
     fun h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr (by
       rw [h]
       unfold kleinInvolution
       ext
       · rw [add_assoc]
         have h2pi : ((Real.pi : AddCircle (2 * Real.pi)) + (Real.pi : AddCircle (2 * Real.pi))) = 0 := by
           rw [← QuotientAddGroup.mk_add, ← two_mul, QuotientAddGroup.eq_zero_iff]
           exact ⟨1, by simp⟩
         rw [h2pi, add_zero]
       · simp)),
     fun h₁ h₂ => by
       rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
       · exact Or.inl (h₁.trans h₂)
       · exact Or.inr (h₁.trans h₂)
       · exact Or.inr (h₁.trans (congrArg kleinInvolution h₂))
       · left
         rw [h₁, h₂]
         unfold kleinInvolution
         ext
         · rw [add_assoc]
           have h2pi : ((Real.pi : AddCircle (2 * Real.pi)) + (Real.pi : AddCircle (2 * Real.pi))) = 0 := by
             rw [← QuotientAddGroup.mk_add, ← two_mul, QuotientAddGroup.eq_zero_iff]
             exact ⟨1, by simp⟩
           rw [h2pi, add_zero]
         · simp⟩

/-- Underlying point set of the Klein bottle `K = T² / J`. -/
abbrev KleinBottleCarrier : Type := Quotient kleinSetoid

/-- Abstract predicate characterizing a concrete model of the unit 2-sphere `S²` equipped
with its standard real analytic structure (via stereographic projection). -/
def IsStandardSphere2 (S : RealAnalyticSurface) : Prop :=
  ∃ e : S.carrier ≃ₜ Sphere2Carrier,
    (∀ i, AnalyticOnNhd ℝ (fun x => (e (S.invFun i x)).1) (S.target i)) ∧
    ∀ p : Sphere2Carrier, ∃ i, e.symm p ∈ S.dom i ∧
      ∀ v : Fin 3 → ℝ, (∑ k : Fin 3, (p.1 k) * (v k)) = 0 →
        ∃ w : Fin 2 → ℝ,
          fderiv ℝ (fun x => (e (S.invFun i x)).1) (S.toFun i (e.symm p)) w = v

/-- Abstract predicate characterizing a concrete model of `ℝP²` as the antipodal quotient
of a standard 2-sphere `S²` by a real analytic 2-sheeted covering map. -/
def IsStandardRP2 (S2 RP2 : RealAnalyticSurface) : Prop :=
  IsStandardSphere2 S2 ∧
  ∃ (π : S2.carrier → RP2.carrier) (ι : S2.carrier → S2.carrier),
    Continuous π ∧ Continuous ι ∧
    Function.Surjective π ∧
    (∀ x, ι (ι x) = x) ∧
    (∀ x, ι x ≠ x) ∧
    (∀ x y, π x = π y ↔ x = y ∨ x = ι y) ∧
    (∀ x, ∃ (i : S2.idx) (j : RP2.idx),
      x ∈ S2.dom i ∧ π x ∈ RP2.dom j ∧
      AnalyticOnNhd ℝ (fun u => RP2.toFun j (π (S2.invFun i u))) (S2.target i) ∧
      ∃ (W : Set S2.carrier) (s : RP2.carrier → S2.carrier),
        IsOpen W ∧ x ∈ W ∧ W ⊆ S2.dom i ∧ Disjoint W (ι '' W) ∧
        IsOpen (π '' W) ∧ π '' W ⊆ RP2.dom j ∧
        ContinuousOn s (π '' W) ∧
        (∀ y ∈ π '' W, s y ∈ W ∧ π (s y) = y) ∧
        (∀ w ∈ W, s (π w) = w) ∧
        AnalyticOnNhd ℝ (fun v => S2.toFun i (s (RP2.invFun j v)))
          (RP2.target j ∩ RP2.invFun j ⁻¹' (π '' W)))

/-- Abstract predicate characterizing a concrete model of the 2-torus `T² = (ℝ/2πℤ)²`
whose local charts are lifts of the standard angle coordinates `(t, x) mod 2π`. -/
def IsStandardTorus2 (T : RealAnalyticSurface) : Prop :=
  ∃ e : T.carrier ≃ₜ Torus2Carrier,
    ∀ i, ∀ u ∈ T.target i,
      e (T.invFun i u) = ((u 0 : AddCircle (2 * Real.pi)), (u 1 : AddCircle (2 * Real.pi)))

/-- Abstract predicate characterizing a concrete model of the Klein bottle `K = T² / J`
with standard double cover `T² → K`. -/
def IsStandardKleinBottle (T K : RealAnalyticSurface) : Prop :=
  IsStandardTorus2 T ∧
  ∃ (eT : T.carrier ≃ₜ Torus2Carrier) (eK : K.carrier ≃ₜ KleinBottleCarrier),
    (∀ i, ∀ u ∈ T.target i,
      eT (T.invFun i u) = ((u 0 : AddCircle (2 * Real.pi)), (u 1 : AddCircle (2 * Real.pi)))) ∧
    (∀ j, ∀ v ∈ K.target j,
      eK (K.invFun j v) =
        Quotient.mk kleinSetoid
          ((v 0 : AddCircle (2 * Real.pi)), (v 1 : AddCircle (2 * Real.pi))))

/-- Explicit distinct angles `x_k ∈ (-1/2, 1/2) ⊂ (-π/3, π/3)` for the `2g - 2` simple
branch points of the genus-`g` double cover `Σ_g → T²` (`g ≥ 2`). -/
noncomputable def branchAngle (g : ℕ) (k : Fin (g - 1)) : ℝ :=
  ((k.1 : ℝ) + 1) / (g : ℝ) - 1 / 2

/-- Explicit real analytic function `h_g : T² → ℂ` with exactly `2g - 2` simple zeros on `T²`,
defining the genus-`g` branched double cover `Σ_g = {((t, x), w) ∈ T² × ℂ : w² = h_g(t, x)}`. -/
noncomputable def branchPoly (g : ℕ) (t x : ℝ) : ℂ :=
  ((2 - Real.cos t - Real.cos x - 1 / 2 : ℝ) : ℂ) +
    Complex.I * ((∏ k : Fin (g - 1), (Real.sin x - Real.sin (branchAngle g k)) : ℝ) : ℂ)

/-- Explicit distinct blow-up centers `(t_j, x_j) ∈ (0, 1) × {0}` on `T²` for the `h - 2`
real projective blow-ups forming `N_h = #^h ℝP²` (`h ≥ 3`). -/
noncomputable def blowupCenter (h : ℕ) (j : Fin (h - 2)) : ℝ × ℝ :=
  (((j.1 : ℝ) + 1) / (h : ℝ), 0)

/-- Exact real analytic vanishing factor `B(t, x) = ∏_j (2 - cos(t - t_j) - cos(x - x_j))`
from §2.2, positive away from the `h - 2` blow-up centers and vanishing to order `2` at each. -/
noncomputable def blowupFactor (h : ℕ) (t x : ℝ) : ℝ :=
  ∏ j : Fin (h - 2),
    (2 - Real.cos (t - (blowupCenter h j).1) - Real.cos (x - (blowupCenter h j).2))

/-- Underlying topological carrier of the genus-`g` branched double cover
`Σ_g = {((t, x), w) ∈ T² × ℂ : w² = branchPoly g t x}` (`g ≥ 2`). -/
abbrev BranchedCoverCarrier (g : ℕ) : Type :=
  {p : Torus2Carrier × ℂ //
    ∃ t x : ℝ,
      p.1 = ((t : AddCircle (2 * Real.pi)), (x : AddCircle (2 * Real.pi))) ∧
      p.2 ^ 2 = branchPoly g t x}

/-- Underlying point set of the real projective blow-up of `T²` at the `h - 2` centers
`blowupCenter h j` (`h ≥ 3`): `T² \ {centers}` together with one projective line `ℝP¹`
over each center. -/
abbrev BlowupCarrier (h : ℕ) : Type :=
  {p : Torus2Carrier // ∀ j : Fin (h - 2),
    p ≠ (((blowupCenter h j).1 : AddCircle (2 * Real.pi)),
         ((blowupCenter h j).2 : AddCircle (2 * Real.pi)))} ⊕
  (Fin (h - 2) × {v : Fin 2 → ℝ // (v 0) ^ 2 + (v 1) ^ 2 = 1})

/-- Purely geometric predicate characterizing a concrete real analytic connected 2-sheeted
cover `Σ_g → T²` simply branched over the `2g - 2` simple zeros of `branchPoly g` (`g ≥ 2`),
with standard projection `π` and unbranched/branching real analytic charts (§2.2).
Contains NO assumption about vector field lifting — the vector field lift and orbit transfer
are proved in Lean. -/
def IsStandardBranchedCover (T2 : RealAnalyticSurface) (g : ℕ) (S : RealAnalyticSurface) : Prop :=
  2 ≤ g ∧ IsStandardTorus2 T2 ∧
  ∃ (eT : T2.carrier ≃ₜ Torus2Carrier) (eS : S.carrier ≃ₜ BranchedCoverCarrier g),
    (∀ i, ∀ u ∈ T2.target i,
      eT (T2.invFun i u) = ((u 0 : AddCircle (2 * Real.pi)), (u 1 : AddCircle (2 * Real.pi)))) ∧
    (∀ i, AnalyticOnNhd ℝ (fun u => (eS (S.invFun i u)).1.2) (S.target i)) ∧
    (∀ i, ∀ u ∈ S.target i,
      ∃ (j : T2.idx),
        eT.symm (eS (S.invFun i u)).1.1 ∈ T2.dom j ∧
        AnalyticAt ℝ (fun v => T2.toFun j (eT.symm (eS (S.invFun i v)).1.1)) u ∧
        ((eS (S.invFun i u)).1.2 ≠ 0 →
          (fderiv ℝ (fun v => T2.toFun j (eT.symm (eS (S.invFun i v)).1.1)) u).toLinearMap.det ≠ 0) ∧
        ((eS (S.invFun i u)).1.2 = 0 →
          (fderiv ℝ (fun v => ![(eS (S.invFun i v)).1.2.re, (eS (S.invFun i v)).1.2.im]) u).toLinearMap.det ≠ 0))

/-- Purely geometric predicate characterizing a concrete real analytic blow-up `N_h` of `T²`
at the `h - 2` distinct centers `blowupCenter h j` (`h ≥ 3`), with standard blow-up map `π`
and local blow-up charts `(s, w) ↦ (t_j + s, x_j + sw)` and `(s, w) ↦ (t_j + sw, x_j + s)` (§2.2).
Contains NO assumption about vector field lifting — the `B(t, x)` factor, `s²`-divisibility,
analytic extension across the exceptional divisor, and orbit transfer are proved in Lean. -/
def IsStandardBlowup (T2 : RealAnalyticSurface) (h : ℕ) (S : RealAnalyticSurface) : Prop :=
  3 ≤ h ∧ IsStandardTorus2 T2 ∧
  ∃ (eT : T2.carrier ≃ₜ Torus2Carrier) (π : S.carrier → T2.carrier),
    Continuous π ∧
    (∀ i, ∀ u ∈ T2.target i,
      eT (T2.invFun i u) = ((u 0 : AddCircle (2 * Real.pi)), (u 1 : AddCircle (2 * Real.pi)))) ∧
    let B : Set T2.carrier :=
      {p | ∃ j : Fin (h - 2),
        eT p = (((blowupCenter h j).1 : AddCircle (2 * Real.pi)),
                ((blowupCenter h j).2 : AddCircle (2 * Real.pi)))}
    -- Away from the `h - 2` blow-up centers, `π` is a real analytic diffeomorphism onto `T² \ B`.
    (∃ inv : T2.carrier → S.carrier,
      ContinuousOn inv Bᶜ ∧
      (∀ p ∈ Bᶜ, π (inv p) = p) ∧
      (∀ q, π q ∈ Bᶜ → inv (π q) = q) ∧
      (∀ (i : S.idx) (j : T2.idx),
        AnalyticOnNhd ℝ (fun u => T2.toFun j (π (S.invFun i u)))
          (S.target i ∩ (fun u => π (S.invFun i u)) ⁻¹' (T2.dom j ∩ Bᶜ))) ∧
      (∀ (j : T2.idx) (i : S.idx),
        AnalyticOnNhd ℝ (fun v => S.toFun i (inv (T2.invFun j v)))
          (T2.target j ∩ (fun v => T2.invFun j v) ⁻¹' Bᶜ ∩
            (fun v => inv (T2.invFun j v)) ⁻¹' S.dom i))) ∧
    -- Around each blow-up center `j`, charts of `S` intersecting `π⁻¹(center j)` are standard
    -- blow-up charts `(s, w) ↦ (t_j + s, x_j + sw)` or `(t_j + sw, x_j + s)`.
    (∀ i : S.idx, ∀ q ∈ S.dom i, π q ∈ B →
      ∃ (j : Fin (h - 2)) (swap : Bool),
        ∀ u ∈ S.target i,
          let c := blowupCenter h j
          eT (π (S.invFun i u)) =
            if swap then
              (((c.1 + u 0 * u 1 : ℝ) : AddCircle (2 * Real.pi)),
               ((c.2 + u 0 : ℝ) : AddCircle (2 * Real.pi)))
            else
              (((c.1 + u 0 : ℝ) : AddCircle (2 * Real.pi)),
               ((c.2 + u 0 * u 1 : ℝ) : AddCircle (2 * Real.pi))))

/-- **External Input (Sphere Preprint, Corollary 1.1):**
Global finiteness for jointly real analytic families of vector fields on the 2-sphere `S²`
over compact real analytic parameter manifolds (*Global finiteness for analytic families on
the sphere*, `agerko1729/o-minimality` rev `5ae44f2cc372`, Section 10.1). -/
def SphereGlobalFiniteness (S2 : RealAnalyticSurface) : Prop :=
  IsStandardSphere2 S2 → HasUniformFiniteness S2

/-- **External Input (Classification of Closed Connected Surfaces + Whitney–Grauert Uniqueness):**
Every closed connected real analytic surface `S` is real-analytically diffeomorphic to one of
the standard real analytic models: `S²`, `ℝP²`, `T²`, the Klein bottle `K`, the orientable
surface `Σ_g` of genus `g ≥ 2` (constructed as a connected 2-sheeted branched cover of `T²`
over `2g - 2` points), or the nonorientable surface `N_h = #^h ℝP²` (`h ≥ 3`, constructed
as the real projective blow-up of `T²` at `h - 2` points). -/
def ClosedSurfaceClassification
    (S2 RP2 T2 K : RealAnalyticSurface)
    (SigmaG : ∀ g : ℕ, 2 ≤ g → RealAnalyticSurface)
    (NonorH : ∀ h : ℕ, 3 ≤ h → RealAnalyticSurface) : Prop :=
  ∀ S : RealAnalyticSurface,
    Nonempty (RealAnalyticDiffeo S.toRealAnalyticManifold S2.toRealAnalyticManifold) ∨
    Nonempty (RealAnalyticDiffeo S.toRealAnalyticManifold RP2.toRealAnalyticManifold) ∨
    Nonempty (RealAnalyticDiffeo S.toRealAnalyticManifold T2.toRealAnalyticManifold) ∨
    Nonempty (RealAnalyticDiffeo S.toRealAnalyticManifold K.toRealAnalyticManifold) ∨
    (∃ (g : ℕ) (hg : 2 ≤ g),
      Nonempty (RealAnalyticDiffeo S.toRealAnalyticManifold (SigmaG g hg).toRealAnalyticManifold)) ∨
    (∃ (h : ℕ) (hh : 3 ≤ h),
      Nonempty (RealAnalyticDiffeo S.toRealAnalyticManifold (NonorH h hh).toRealAnalyticManifold))

/-! ## 3. O-minimal structures and named external inputs for §3 -/

/-- A subset of `ℝ` is a finite union of singletons and open intervals
(possibly unbounded). -/
def IsFiniteUnionOfPointsAndIntervals (A : Set ℝ) : Prop :=
  ∃ (pts : Finset ℝ) (I : Finset (WithBot ℝ × WithTop ℝ)),
    A = (pts : Set ℝ) ∪
      ⋃ p ∈ I, {x : ℝ | p.1 < (x : WithBot ℝ) ∧ (x : WithTop ℝ) < p.2}

/-- Axiomatic geometric o-minimal structure on `ℝ` expanding the real ordered field
(van den Dries, *Tame Topology and O-Minimal Structures*, Ch. 1). -/
structure OMinimalStructure where
  /-- Graded collection of definable subsets of `ℝ^n`. -/
  IsDefinable : ∀ {n : ℕ}, Set (Fin n → ℝ) → Prop
  /-- Empty set is definable in every dimension. -/
  empty_mem : ∀ n, IsDefinable (∅ : Set (Fin n → ℝ))
  /-- Closure under complements. -/
  compl_mem : ∀ {n} {A : Set (Fin n → ℝ)}, IsDefinable A → IsDefinable Aᶜ
  /-- Closure under binary unions. -/
  union_mem : ∀ {n} {A B : Set (Fin n → ℝ)}, IsDefinable A → IsDefinable B → IsDefinable (A ∪ B)
  /-- Closure under right cylinder (dropping last coordinate). -/
  cyl_right : ∀ {n} {A : Set (Fin n → ℝ)},
    IsDefinable A → IsDefinable {z : Fin (n + 1) → ℝ | Fin.init z ∈ A}
  /-- Closure under left cylinder (dropping first coordinate). -/
  cyl_left : ∀ {n} {A : Set (Fin n → ℝ)},
    IsDefinable A → IsDefinable {z : Fin (n + 1) → ℝ | (fun i => z i.succ) ∈ A}
  /-- Closure under projection (existential quantification over last coordinate). -/
  proj_mem : ∀ {n} {A : Set (Fin (n + 1) → ℝ)},
    IsDefinable A → IsDefinable {x : Fin n → ℝ | ∃ t : ℝ, Fin.snoc x t ∈ A}
  /-- Order comparisons `x_i < x_j` are definable. -/
  lt_mem : ∀ (n : ℕ) (i j : Fin n), IsDefinable {x : Fin n → ℝ | x i < x j}
  /-- Real polynomial zero sets are definable. -/
  poly_zero_mem : ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℝ),
    IsDefinable {x : Fin n → ℝ | MvPolynomial.eval x P = 0}
  /-- O-minimality axiom: every 1D definable set is a finite union of points and open intervals. -/
  ominimal_one : ∀ {A : Set (Fin 1 → ℝ)}, IsDefinable A →
    IsFiniteUnionOfPointsAndIntervals {t : ℝ | ![t] ∈ A}

/-- A function `f : U → ℝ` on `U ⊆ ℝ^n` is `M`-definable when its graph is `M`-definable. -/
def OMinimalStructure.IsDefinableFun (M : OMinimalStructure) {n : ℕ}
    (U : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ) : Prop :=
  M.IsDefinable {z : Fin (n + 1) → ℝ | Fin.init z ∈ U ∧ z (Fin.last n) = f (Fin.init z)}

/-- An o-minimal structure expands `ℝ_an` when every real analytic function defined on a
neighborhood of a compact box `∏ i, [a_i, b_i]` has definable graph on that box. -/
def OMinimalStructure.ExpandsRan (M : OMinimalStructure) : Prop :=
  ∀ (n : ℕ) (a b : Fin n → ℝ) (U : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ),
    IsOpen U → (∀ x, (∀ i, a i ≤ x i ∧ x i ≤ b i) → x ∈ U) →
    AnalyticOnNhd ℝ f U →
    M.IsDefinableFun {x | ∀ i, a i ≤ x i ∧ x i ≤ b i} f

/-- Uniform finiteness of finite fibers in an o-minimal structure (van den Dries, Ch. 3,
Cor. 3.6): if every fiber `{y | Fin.append a y ∈ B}` is finite, fiber cardinalities are
uniformly bounded. -/
def OMinimalStructure.HasUniformFiniteness (M : OMinimalStructure) : Prop :=
  ∀ {n m : ℕ} {B : Set (Fin (n + m) → ℝ)}, M.IsDefinable B →
    (∀ a : Fin n → ℝ, {y : Fin m → ℝ | Fin.append a y ∈ B}.Finite) →
    ∃ N : ℕ, ∀ a : Fin n → ℝ, {y : Fin m → ℝ | Fin.append a y ∈ B}.encard ≤ (N : ℕ∞)

/-- `M` is an expansion of an o-minimal structure `Ran` when every `Ran`-definable set is
`M`-definable. -/
def OMinimalStructure.Expands (M Ran : OMinimalStructure) : Prop :=
  ∀ {n : ℕ} (A : Set (Fin n → ℝ)), Ran.IsDefinable A → M.IsDefinable A

/-- **External Input (Sphere Preprint, Theorem B):**
Given the globally subanalytic o-minimal structure `Ran` (`Ran.ExpandsRan`) and an
o-minimal expansion `M` of `Ran`, for every globally subanalytic (`Ran`-definable) domain
`Ω ⊆ ℝ^m × ℝ²` with open fibers `Ω_a` and globally subanalytic (`Ran`-definable) slope
`f : Ω → ℝ` that is `C¹` in `(x, y)` on each fiber `Ω_a`, the joint maximal-interval
solution graph of `Y' = f(a, x, Y), Y(x₀) = y₀` is `M`-definable
(*Global finiteness for analytic families on the sphere*, `agerko1729/o-minimality`
rev `5ae44f2cc372`, p. 3). -/
def SphereTheoremB (Ran M : OMinimalStructure) : Prop :=
  Ran.ExpandsRan ∧ M.Expands Ran ∧
  ∀ (m : ℕ) (Ω : Set (Fin (m + 2) → ℝ)) (f : (Fin (m + 2) → ℝ) → ℝ),
    Ran.IsDefinable Ω →
    Ran.IsDefinableFun Ω f →
    (∀ a : Fin m → ℝ, IsOpen {p : Fin 2 → ℝ | Fin.append a p ∈ Ω}) →
    (∀ a : Fin m → ℝ,
      ContDiffOn ℝ 1 (fun p : Fin 2 → ℝ => f (Fin.append a p))
        {p : Fin 2 → ℝ | Fin.append a p ∈ Ω}) →
    M.IsDefinable
      {w : Fin (m + 4) → ℝ |
        ∃ (a : Fin m → ℝ) (x₀ y₀ x y : ℝ) (I : Set ℝ) (Y : ℝ → ℝ),
          (∀ i : Fin m, w (Fin.castAdd 4 i) = a i) ∧
          w (Fin.natAdd m 0) = x₀ ∧
          w (Fin.natAdd m 1) = y₀ ∧
          w (Fin.natAdd m 2) = x ∧
          w (Fin.natAdd m 3) = y ∧
          IsOpen I ∧ OrdConnected I ∧ x₀ ∈ I ∧ x ∈ I ∧
          Y x₀ = y₀ ∧ Y x = y ∧
          (∀ t ∈ I, Fin.append a ![t, Y t] ∈ Ω) ∧
          (∀ t ∈ I, HasDerivAt Y (f (Fin.append a ![t, Y t])) t) ∧
          (∀ (I' : Set ℝ) (Y' : ℝ → ℝ),
            IsOpen I' → OrdConnected I' → x₀ ∈ I' → Y' x₀ = y₀ →
            (∀ t ∈ I', Fin.append a ![t, Y' t] ∈ Ω) →
            (∀ t ∈ I', HasDerivAt Y' (f (Fin.append a ![t, Y' t])) t) →
            I' ⊆ I)}

/-- Standard o-minimal geometry properties for an o-minimal structure `M` on `ℝ`
(van den Dries, *Tame Topology and O-Minimal Structures*, Chapters 3, 7, 9):
uniform finiteness of finite fibers, `C¹` cell decomposition, and definable triviality
of connectedness in definable families. -/
structure OMinimalStandardProperties (M : OMinimalStructure) : Prop where
  /-- Uniform finiteness of finite fibers (van den Dries, Ch. 3, Cor. 3.6). -/
  uniform_finiteness : M.HasUniformFiniteness
  /-- Every discrete definable subset of `ℝ^d` is finite (van den Dries, Ch. 3, Cor. 2.11). -/
  definable_discrete_finite :
    ∀ {d : ℕ} {D : Set (Fin d → ℝ)}, M.IsDefinable D →
      (∀ x ∈ D, ∃ ε > 0, ∀ y ∈ D, (∀ i, |y i - x i| < ε) → y = x) → D.Finite
  /-- Definable triviality implies that disconnectedness of fibers in a definable family
  of subsets of `ℝ^D` is a definable condition on parameters (van den Dries, Ch. 9, Thm. 1.2). -/
  definable_disconnected :
    ∀ {n D : ℕ} {E : Set (Fin (n + D) → ℝ)}, M.IsDefinable E →
      M.IsDefinable {a : Fin n → ℝ | ¬ IsPreconnected {y : Fin D → ℝ | Fin.append a y ∈ E}}

/-- Consistent two-sided crossing structure for a separating periodic orbit `O` on an
oriented surface `S`: `Oᶜ = U₊ ⊔ U₋` is a separation into disjoint open sets such that
every oriented transverse arc crosses `O` strictly from `U₋` to `U₊` (or always `U₊` to `U₋`)
according to the sign of `det2 (τ', X)`. -/
def HasConsistentCrossingSide {S : RealAnalyticSurface} (X : AnalyticVectorField S)
    (O : Set S.carrier) : Prop :=
  ∃ Upos Uneg : Set S.carrier,
    IsOpen Upos ∧ IsOpen Uneg ∧ Disjoint Upos Uneg ∧ Upos ∪ Uneg = Oᶜ ∧
    ∀ (a b : ℝ) (τ : ℝ → S.carrier) (i : S.idx),
      ContinuousOn τ (Ioo a b) →
      (∀ s ∈ Ioo a b, τ s ∈ S.dom i) →
      (∀ s ∈ Ioo a b, HasDerivAt (fun u => S.toFun i (τ u)) (deriv (fun u => S.toFun i (τ u)) s) s) →
      (∀ s ∈ Ioo a b, 0 < det2 (deriv (fun u => S.toFun i (τ u)) s) (X.localVec i (S.toFun i (τ s)))) →
      ∀ s ∈ Ioo a b, τ s ∈ O →
        (∃ ε > 0, (∀ u ∈ Ioo (s - ε) s, τ u ∈ Uneg) ∧ (∀ u ∈ Ioo s (s + ε), τ u ∈ Upos))

/-- A finite `C¹` transverse/tangent cell decomposition of the regular locus of a member
`X` on `S` into `K_open` open planar cells (on each of which a chosen coordinate increases
strictly along integral curves), `K_trans` oriented transverse open arcs, `K_tang` tangent
open arcs (each lying in a single trajectory), and `K_pt` isolated regular points. -/
structure RegularCellDecomposition {S : RealAnalyticSurface} (X : AnalyticVectorField S) where
  /-- Number of open planar cells. -/
  kOpen : ℕ
  /-- Number of oriented transverse open arcs. -/
  kTrans : ℕ
  /-- Number of tangent open arcs. -/
  kTang : ℕ
  /-- Number of 0-dimensional regular point cells. -/
  kPt : ℕ
  /-- Open planar cells. -/
  openCells : Fin kOpen → Set S.carrier
  /-- Each open cell admits a strictly increasing continuous coordinate along integral curves. -/
  openCell_monotone : ∀ c : Fin kOpen, ∃ f : S.carrier → ℝ,
    ∀ (γ : ℝ → S.carrier) (a b : ℝ), a < b → IsIntegralCurve X γ →
      (∀ t ∈ Icc a b, γ t ∈ openCells c) → f (γ a) < f (γ b)
  /-- Oriented transverse open arcs. -/
  transArcs : Fin kTrans → Set S.carrier
  /-- Each transverse arc is parameterized as an oriented curve with positive determinant
  against `X`. -/
  transArc_param : ∀ c : Fin kTrans,
    ∃ (a b : ℝ) (τ : ℝ → S.carrier) (i : S.idx),
      a < b ∧ ContinuousOn τ (Ioo a b) ∧
      (∀ s ∈ Ioo a b, τ s ∈ S.dom i) ∧
      (∀ s ∈ Ioo a b, HasDerivAt (fun u => S.toFun i (τ u)) (deriv (fun u => S.toFun i (τ u)) s) s) ∧
      (∀ s ∈ Ioo a b, 0 < det2 (deriv (fun u => S.toFun i (τ u)) s) (X.localVec i (S.toFun i (τ s)))) ∧
      transArcs c = τ '' Ioo a b
  /-- Tangent open arcs. -/
  tangArcs : Fin kTang → Set S.carrier
  /-- Each tangent open arc admits a strictly increasing coordinate along integral curves. -/
  tangArc_monotone : ∀ c : Fin kTang, ∃ f : S.carrier → ℝ,
    ∀ (γ : ℝ → S.carrier) (a b : ℝ), a < b → IsIntegralCurve X γ →
      (∀ t ∈ Icc a b, γ t ∈ tangArcs c) → f (γ a) < f (γ b)
  /-- Each tangent open arc is a connected piece of a single trajectory: along any minimal
  period `[t₀, t₀ + T)` (where `γ` is injective), the preimage of `tangArcs c` is a single
  circular interval. -/
  tangArc_single_interval : ∀ c : Fin kTang,
    ∀ (γ : ℝ → S.carrier) (T : ℝ),
      0 < T → Function.Periodic γ T → IsIntegralCurve X γ →
      (∀ t₀ : ℝ, Set.InjOn γ (Ico t₀ (t₀ + T))) →
      ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → t₂ < t₁ + T →
        γ t₁ ∈ tangArcs c → γ t₂ ∈ tangArcs c →
        (∀ t ∈ Icc t₁ t₂, γ t ∈ tangArcs c) ∨
        (∀ t ∈ Icc t₂ (t₁ + T), γ t ∈ tangArcs c)
  /-- 0-dimensional regular points. -/
  ptCells : Fin kPt → S.carrier
  /-- Every point of any periodic orbit lies in one of the cells. -/
  covers_periodic : ∀ (O : Set S.carrier), IsPeriodicOrbit X O →
    ∀ x ∈ O,
      (∃ c, x ∈ openCells c) ∨ (∃ c, x ∈ transArcs c) ∨
      (∃ c, x ∈ tangArcs c) ∨ (∃ c, x = ptCells c)
  /-- Open cells are pairwise disjoint from each other and from the 1- and 0-cells. -/
  openCells_open : ∀ c, IsOpen (openCells c)
  /-- Open cells are disjoint from all transverse arcs, tangent arcs, and point cells. -/
  openCells_disjoint : ∀ c,
    (∀ c', c ≠ c' → Disjoint (openCells c) (openCells c')) ∧
    (∀ j, Disjoint (openCells c) (transArcs j)) ∧
    (∀ j, Disjoint (openCells c) (tangArcs j)) ∧
    (∀ j, ptCells j ∉ openCells c)

/-- Geometric interface bundling the Section 3 real analytic surface setup as an explicit
hypothesis: consistent crossing sides for separating periodic orbits on an oriented surface,
a real analytic Grauert embedding into `ℝ^embDim` with finite `Ran`-definable coordinate-box
scalar ODE charts and a uniformly bounded `C¹` regular cell decomposition (including both
directions of the periodic-orbit / cyclic-chain correspondence), local flow-box isolation,
and an assumed `M`-definable family of analytic first-return germs covering all separating
limit cycles. In the paper (Section 3), the box/cell decomposition, orbit-chain
correspondence, local isolation test, and definability of the composed return-germ family
are argued geometrically; here they are passed explicitly as inputs. Given this interface,
`SphereTheoremB Ran M`, and `OMinimalStandardProperties M`, Lean proves single crossing of
transverse arcs, bounded piece count `L`, definability of cyclic `≤ L`-piece orbit chains
via `SphereTheoremB`, definability and isolation of lex-min representatives, uniform count
`N₀`, non-identity (finite order) of isolated return germs, the logarithmic-derivative order
limit, 1D o-minimal finiteness of integer sets, and the uniform total multiplicity bound. -/
structure AnalyticSurfaceOminSetup {m : ℕ} {P : RealAnalyticManifold m}
    {S : RealAnalyticSurface} (F : AnalyticVectorFieldFamily P S)
    (Ran M : OMinimalStructure) : Prop where
  /-- Orientable Jordan separation: every separating periodic orbit of every member has a
  consistent crossing side. -/
  consistent_side : ∀ (p : P.carrier) (O : Set S.carrier),
    IsSeparatingPeriodicOrbit (F.eval p) O → HasConsistentCrossingSide (F.eval p) O
  /-- Grauert real analytic embedding into `ℝ^embDim` and finite coordinate-box cover with
  uniformly bounded `C¹` cell decomposition and `Ran`-definable scalar ODE slopes on open
  domains (compact boxes + van den Dries `C¹` cell decomposition + `Ran.ExpandsRan`). -/
  box_atlas_and_cells :
    ∃ (embDim kBox Bcell : ℕ)
      (emb : S.carrier → (Fin embDim → ℝ))
      (paramDim : ℕ) (paramCoord : P.carrier → (Fin paramDim → ℝ))
      (boxDom : Fin kBox → Set (Fin (paramDim + 2) → ℝ))
      (boxSlope : Fin kBox → (Fin (paramDim + 2) → ℝ) → ℝ)
      (boxToEmb : Fin kBox → (Fin 2 → ℝ) → (Fin embDim → ℝ)),
      Function.Injective emb ∧
      Continuous emb ∧
      M.IsDefinable (Set.range emb) ∧
      (∀ b : Fin kBox,
        Ran.IsDefinable (boxDom b) ∧
        Ran.IsDefinableFun (boxDom b) (boxSlope b) ∧
        (∀ a : Fin paramDim → ℝ, IsOpen {q : Fin 2 → ℝ | Fin.append a q ∈ boxDom b}) ∧
        (∀ a : Fin paramDim → ℝ,
          ContDiffOn ℝ 1 (fun q : Fin 2 → ℝ => boxSlope b (Fin.append a q))
            {q : Fin 2 → ℝ | Fin.append a q ∈ boxDom b}) ∧
        (∀ j : Fin embDim, M.IsDefinableFun Set.univ (fun q : Fin 2 → ℝ => boxToEmb b q j))) ∧
      (∀ p : P.carrier,
        ∃ D : RegularCellDecomposition (F.eval p),
          D.kTrans + D.kTang + D.kPt ≤ Bcell ∧
          -- Every maximal monotone piece of a periodic orbit inside an open cell or tangent arc
          -- is a scalar ODE graph `(t, Y t)` of `boxSlope b` in `boxDom b`, mapped by `boxToEmb b`.
          (∀ (O : Set S.carrier) (γ : ℝ → S.carrier) (T : ℝ),
            0 < T → Function.Periodic γ T → IsIntegralCurve (F.eval p) γ → Set.range γ = O →
            ∀ (t₁ t₂ : ℝ), t₁ < t₂ →
              (∀ t ∈ Ioo t₁ t₂, (∃ c, γ t ∈ D.openCells c) ∨ (∃ c, γ t ∈ D.tangArcs c)) →
              ∃ (b : Fin kBox) (x₀ y₀ x₁ y₁ : ℝ) (I : Set ℝ) (Y : ℝ → ℝ),
                x₀ < x₁ ∧ IsOpen I ∧ OrdConnected I ∧ Icc x₀ x₁ ⊆ I ∧
                Y x₀ = y₀ ∧ Y x₁ = y₁ ∧
                (∀ x ∈ I, Fin.append (paramCoord p) ![x, Y x] ∈ boxDom b) ∧
                (∀ x ∈ I, HasDerivAt Y (boxSlope b (Fin.append (paramCoord p) ![x, Y x])) x) ∧
                (∀ (I' : Set ℝ) (Y' : ℝ → ℝ),
                  IsOpen I' → OrdConnected I' → x₀ ∈ I' → Y' x₀ = y₀ →
                  (∀ x ∈ I', Fin.append (paramCoord p) ![x, Y' x] ∈ boxDom b) →
                  (∀ x ∈ I', HasDerivAt Y' (boxSlope b (Fin.append (paramCoord p) ![x, Y' x])) x) →
                  I' ⊆ I) ∧
                boxToEmb b ![x₀, y₀] = emb (γ t₁) ∧
                boxToEmb b ![x₁, y₁] = emb (γ t₂) ∧
                emb '' (γ '' Icc t₁ t₂) = (fun x => boxToEmb b ![x, Y x]) '' Icc x₀ x₁) ∧
          -- Conversely, any cyclic chain of scalar ODE graphs with positive extent and
          -- closure traces a genuine periodic orbit of `F.eval p`.
          (∀ (L : ℕ) (bs : Fin (L + 1) → Fin kBox)
              (x₀s y₀s x₁s y₁s : Fin (L + 1) → ℝ)
              (Ys : Fin (L + 1) → ℝ → ℝ),
            (∀ k : Fin (L + 1), x₀s k < x₁s k ∧
              Ys k (x₀s k) = y₀s k ∧ Ys k (x₁s k) = y₁s k ∧
              (∀ x ∈ Icc (x₀s k) (x₁s k),
                Fin.append (paramCoord p) ![x, Ys k x] ∈ boxDom (bs k) ∧
                HasDerivAt (Ys k) (boxSlope (bs k) (Fin.append (paramCoord p) ![x, Ys k x])) x)) →
            (∀ k : Fin (L + 1),
              boxToEmb (bs k) ![x₁s k, y₁s k] =
                boxToEmb (bs ⟨(k.1 + 1) % (L + 1), Nat.mod_lt _ (Nat.succ_pos L)⟩)
                  ![x₀s ⟨(k.1 + 1) % (L + 1), Nat.mod_lt _ (Nat.succ_pos L)⟩,
                    y₀s ⟨(k.1 + 1) % (L + 1), Nat.mod_lt _ (Nat.succ_pos L)⟩]) →
            ∃ O : Set S.carrier, IsPeriodicOrbit (F.eval p) O ∧
              emb '' O = ⋃ k : Fin (L + 1),
                (fun x => boxToEmb (bs k) ![x, Ys k x]) '' Icc (x₀s k) (x₁s k)))
  /-- Flow-box isolation & definable analytic return-map family (via analytic IFT and
  composition of `≤ L` chart-transition return maps, §3):
  (i) near any isolated periodic orbit `O`, there is a short oriented transverse arc `τ`
      through any point `x ∈ O` such that any periodic orbit `O'` with a point sufficiently
      close to `x` and meeting `τ` at most once coincides with `O`;
  (ii) there is an `M`-definable family `{R_θ : θ ∈ Θ}` of real analytic germs at `0` with
       `R_θ(0) = 0` containing a regular transverse first-return map for every isolated
       separating periodic orbit of every member `F.eval p` (non-identity / finite vanishing
       order, logarithmic-derivative limit, and 1D o-minimal finiteness are proved in Lean). -/
  flow_box_and_ift :
    (∀ (p : P.carrier) (O : Set S.carrier),
      IsIsolatedPeriodicOrbit (F.eval p) O →
      ∀ x ∈ O, ∃ (a b : ℝ) (τ : ℝ → S.carrier) (i : S.idx) (U : Set S.carrier),
        a < b ∧ ContinuousOn τ (Ioo a b) ∧ IsOpen U ∧ x ∈ U ∧
        (∀ s ∈ Ioo a b, τ s ∈ S.dom i) ∧
        (∀ s ∈ Ioo a b, HasDerivAt (fun u => S.toFun i (τ u)) (deriv (fun u => S.toFun i (τ u)) s) s) ∧
        (∀ s ∈ Ioo a b, 0 < det2 (deriv (fun u => S.toFun i (τ u)) s) (F.eval p |>.localVec i (S.toFun i (τ s)))) ∧
        ∀ O' : Set S.carrier, IsPeriodicOrbit (F.eval p) O' →
          (∃ y ∈ O', y ∈ U) →
          ((O' ∩ τ '' Ioo a b).Subsingleton) → O' = O) ∧
    (∃ (qRet : ℕ) (Θ : Set (Fin qRet → ℝ)) (R : (Fin qRet → ℝ) → ℝ → ℝ),
      M.IsDefinable Θ ∧
      M.IsDefinable {z : Fin (qRet + 2) → ℝ |
        (fun i => z (Fin.castAdd 2 i)) ∈ Θ ∧
        R (fun i => z (Fin.castAdd 2 i)) (z (Fin.natAdd qRet 0)) = z (Fin.natAdd qRet 1)} ∧
      (∀ θ ∈ Θ, R θ 0 = 0 ∧ AnalyticAt ℝ (R θ) 0) ∧
      (∀ (p : P.carrier) (O : Set S.carrier),
        IsIsolatedPeriodicOrbit (F.eval p) O →
        IsSeparatingPeriodicOrbit (F.eval p) O →
        ∃ θ ∈ Θ, ∃ δ > 0, HasTransverseFirstReturn (F.eval p) O (R θ) δ))

/-! ## 4. Smooth one-parameter torus families and named external input for §4 -/

/-- Canonical parameter-times-torus domain `[0, 1] × ℝ × ℝ`. -/
def torusFamilyDom : Set (ℝ × ℝ × ℝ) :=
  Icc (0 : ℝ) 1 ×ˢ Set.univ

/-- A `C^∞` one-parameter family of vector fields on the 2-torus `T² = (ℝ / ℤ)²`
parametrized by `λ ∈ [0, 1]`, represented as a function `ℝ × ℝ × ℝ → ℝ × ℝ` that is `C^∞`
on `[0, 1] × ℝ × ℝ`, `1`-periodic in `(t, x)`, and normalized to `0` for `λ ∉ [0, 1]`
so that the joint `C^∞` Fréchet distance on `[0, 1]³` is a genuine complete metric.
Note: `ContDiffOn ℝ ∞` denotes `C^∞` (smooth), NOT `ContDiffOn ℝ ⊤` (analytic). -/
structure SmoothTorusFamily where
  /-- Velocity field `(λ, t, x) ↦ (dt/ds, dx/ds)`. -/
  vec : ℝ × ℝ × ℝ → ℝ × ℝ
  /-- Smoothness (`C^∞`, i.e., `∞ : WithTop ℕ∞`) on `[0, 1] × ℝ × ℝ`. -/
  smooth : ContDiffOn ℝ ∞ vec torusFamilyDom
  /-- `1`-periodicity in `t`. -/
  periodic_t : ∀ lam t x, vec (lam, t + 1, x) = vec (lam, t, x)
  /-- `1`-periodicity in `x`. -/
  periodic_x : ∀ lam t x, vec (lam, t, x + 1) = vec (lam, t, x)
  /-- Normalization outside `λ ∈ [0, 1]`. -/
  zero_outside : ∀ lam t x, lam ∉ Icc (0 : ℝ) 1 → vec (lam, t, x) = 0

/-- First component `dt/ds` of a smooth torus family. -/
def SmoothTorusFamily.vt (V : SmoothTorusFamily) (lam t x : ℝ) : ℝ :=
  (V.vec (lam, t, x)).1

/-- Second component `dx/ds` of a smooth torus family. -/
def SmoothTorusFamily.vx (V : SmoothTorusFamily) (lam t x : ℝ) : ℝ :=
  (V.vec (lam, t, x)).2

/-- Extensionality for smooth torus families. -/
@[ext]
theorem SmoothTorusFamily.ext {V W : SmoothTorusFamily}
    (h : ∀ p, V.vec p = W.vec p) : V = W := by
  cases V; cases W; congr; funext p; exact h p

/-- Supremum norm of the `k`-th Fréchet derivative within `[0, 1] × ℝ × ℝ` of `V - W`
on the compact unit cube `[0, 1]³`. -/
noncomputable def SmoothTorusFamily.ckNorm (k : ℕ) (V W : SmoothTorusFamily) : ℝ :=
  sSup ((fun p : ℝ × ℝ × ℝ =>
    ‖iteratedFDerivWithin ℝ k (fun q => V.vec q - W.vec q) torusFamilyDom p‖) ''
    (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)))

/-- Joint `C^∞` Fréchet distance on `SmoothTorusFamily`:
`d(V, W) = ∑' k : ℕ, (1/2)^k * min 1 (‖D^k(V - W)‖_{∞, [0,1]³})`. -/
noncomputable def SmoothTorusFamily.frechetDist (V W : SmoothTorusFamily) : ℝ :=
  ∑' k : ℕ, (1 / 2 : ℝ) ^ k * min 1 (SmoothTorusFamily.ckNorm k V W)

/-- The unit cube `[0, 1]³` inside `torusFamilyDom`. -/
def torusUnitCube : Set (ℝ × ℝ × ℝ) :=
  Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)

lemma torusUnitCube_compact : IsCompact torusUnitCube :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

lemma torusUnitCube_nonempty : torusUnitCube.Nonempty :=
  ⟨(0, 0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩⟩⟩

lemma torusUnitCube_subset_dom : torusUnitCube ⊆ torusFamilyDom := by
  intro p hp
  exact ⟨hp.1, trivial⟩

lemma uniqueDiffOn_torusFamilyDom : UniqueDiffOn ℝ torusFamilyDom :=
  UniqueDiffOn.prod (uniqueDiffOn_Icc zero_lt_one) uniqueDiffOn_univ

lemma SmoothTorusFamily.ckNorm_continuousOn (k : ℕ) (V W : SmoothTorusFamily) :
    ContinuousOn (fun p => ‖iteratedFDerivWithin ℝ k (fun q => V.vec q - W.vec q) torusFamilyDom p‖)
      torusUnitCube := by
  have hdiff : ContDiffOn ℝ ∞ (fun q => V.vec q - W.vec q) torusFamilyDom :=
    V.smooth.sub W.smooth
  have hcont : ContinuousOn (iteratedFDerivWithin ℝ k (fun q => V.vec q - W.vec q) torusFamilyDom)
      torusFamilyDom :=
    hdiff.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) uniqueDiffOn_torusFamilyDom
  exact (hcont.mono torusUnitCube_subset_dom).norm

lemma SmoothTorusFamily.ckNorm_bddAbove (k : ℕ) (V W : SmoothTorusFamily) :
    BddAbove ((fun p => ‖iteratedFDerivWithin ℝ k (fun q => V.vec q - W.vec q) torusFamilyDom p‖) ''
      torusUnitCube) :=
  (torusUnitCube_compact.image_of_continuousOn (ckNorm_continuousOn k V W)).bddAbove

lemma SmoothTorusFamily.ckNorm_nonneg (k : ℕ) (V W : SmoothTorusFamily) :
    0 ≤ ckNorm k V W := by
  unfold ckNorm
  change 0 ≤ sSup (_ '' torusUnitCube)
  obtain ⟨p, hp⟩ := torusUnitCube_nonempty
  exact le_trans (norm_nonneg _) (le_csSup (ckNorm_bddAbove k V W) ⟨p, hp, rfl⟩)

lemma SmoothTorusFamily.ckNorm_self (k : ℕ) (V : SmoothTorusFamily) :
    ckNorm k V V = 0 := by
  unfold ckNorm
  change sSup (_ '' torusUnitCube) = 0
  have hzero : ∀ p ∈ torusUnitCube,
      ‖iteratedFDerivWithin ℝ k (fun q => V.vec q - V.vec q) torusFamilyDom p‖ = 0 := by
    intro p _
    have hfun : (fun q => V.vec q - V.vec q) = fun _ => (0 : ℝ × ℝ) := by
      funext q; exact sub_self _
    rw [hfun]
    cases k with
    | zero => simp
    | succ k =>
      rw [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero k)]
      simp
  apply le_antisymm
  · apply csSup_le (torusUnitCube_nonempty.image _)
    rintro _ ⟨p, hp, rfl⟩
    exact le_of_eq (hzero p hp)
  · exact ckNorm_nonneg k V V

lemma SmoothTorusFamily.ckNorm_comm (k : ℕ) (V W : SmoothTorusFamily) :
    ckNorm k V W = ckNorm k W V := by
  unfold ckNorm
  have hfun : (fun q => V.vec q - W.vec q) = -(fun q => W.vec q - V.vec q) := by
    funext q; exact (neg_sub (W.vec q) (V.vec q)).symm
  congr 1; apply Set.image_congr; intro p hp
  rw [hfun, iteratedFDerivWithin_neg_apply uniqueDiffOn_torusFamilyDom (torusUnitCube_subset_dom hp),
    norm_neg]

lemma SmoothTorusFamily.ckNorm_triangle (k : ℕ) (V W Z : SmoothTorusFamily) :
    ckNorm k V Z ≤ ckNorm k V W + ckNorm k W Z := by
  unfold ckNorm
  change sSup (_ '' torusUnitCube) ≤ sSup (_ '' torusUnitCube) + sSup (_ '' torusUnitCube)
  apply csSup_le (torusUnitCube_nonempty.image _)
  rintro _ ⟨p, hp, rfl⟩
  dsimp only
  have hfun : (fun q => V.vec q - Z.vec q) =
      (fun q => V.vec q - W.vec q) + (fun q => W.vec q - Z.vec q) := by
    funext q; simp [Pi.add_apply]
  have h1 : ContDiffOn ℝ k (fun q => V.vec q - W.vec q) torusFamilyDom :=
    (V.smooth.sub W.smooth).of_le (by exact_mod_cast le_top)
  have h2 : ContDiffOn ℝ k (fun q => W.vec q - Z.vec q) torusFamilyDom :=
    (W.smooth.sub Z.smooth).of_le (by exact_mod_cast le_top)
  rw [hfun, iteratedFDerivWithin_add_apply (h1 _ (torusUnitCube_subset_dom hp))
    (h2 _ (torusUnitCube_subset_dom hp)) uniqueDiffOn_torusFamilyDom (torusUnitCube_subset_dom hp)]
  exact le_trans (norm_add_le _ _)
    (add_le_add (le_csSup (ckNorm_bddAbove k V W) ⟨p, hp, rfl⟩)
      (le_csSup (ckNorm_bddAbove k W Z) ⟨p, hp, rfl⟩))

lemma SmoothTorusFamily.vec_eq_of_ckNorm_zero {V W : SmoothTorusFamily}
    (h : ckNorm 0 V W = 0) : V = W := by
  apply SmoothTorusFamily.ext
  rintro ⟨lam, t, x⟩
  by_cases hlam : lam ∈ Icc (0 : ℝ) 1
  · have hper : ∀ (F : SmoothTorusFamily) (a b : ℝ),
        F.vec (lam, a, b) = F.vec (lam, Int.fract a, Int.fract b) := by
      intro F a b
      have ht : ∀ n : ℤ, F.vec (lam, a + n, b) = F.vec (lam, a, b) := by
        intro n
        induction n using Int.induction_on with
        | zero => simp
        | succ n ih =>
          rw [Int.cast_add, Int.cast_one, ← add_assoc, F.periodic_t, ih]
        | pred n ih =>
          have hstep := F.periodic_t lam (a + (-(n : ℝ) - 1)) b
          have heq1 : a + (-(n : ℝ) - 1) + 1 = a + (↑(-(n : ℤ)) : ℝ) := by push_cast; ring
          have heq2 : a + (↑(-(n : ℤ) - 1) : ℝ) = a + (-(n : ℝ) - 1) := by push_cast; ring
          rw [heq2, ← hstep, heq1, ih]
      have hx : ∀ n : ℤ, F.vec (lam, Int.fract a, b + n) = F.vec (lam, Int.fract a, b) := by
        intro n
        induction n using Int.induction_on with
        | zero => simp
        | succ n ih =>
          rw [Int.cast_add, Int.cast_one, ← add_assoc, F.periodic_x, ih]
        | pred n ih =>
          have hstep := F.periodic_x lam (Int.fract a) (b + (-(n : ℝ) - 1))
          have heq1 : b + (-(n : ℝ) - 1) + 1 = b + (↑(-(n : ℤ)) : ℝ) := by push_cast; ring
          have heq2 : b + (↑(-(n : ℤ) - 1) : ℝ) = b + (-(n : ℝ) - 1) := by push_cast; ring
          rw [heq2, ← hstep, heq1, ih]
      have h1 : F.vec (lam, Int.fract a, b) = F.vec (lam, a, b) := by
        have : Int.fract a = a + (↑(-⌊a⌋) : ℝ) := by simp [Int.fract, sub_eq_add_neg]
        rw [this, ht (-⌊a⌋)]
      have h2 : F.vec (lam, Int.fract a, Int.fract b) = F.vec (lam, Int.fract a, b) := by
        have : Int.fract b = b + (↑(-⌊b⌋) : ℝ) := by simp [Int.fract, sub_eq_add_neg]
        rw [this, hx (-⌊b⌋)]
      rw [h2, h1]
    rw [hper V t x, hper W t x]
    set p : ℝ × ℝ × ℝ := (lam, Int.fract t, Int.fract x)
    have hp : p ∈ torusUnitCube :=
      ⟨hlam, ⟨⟨Int.fract_nonneg t, le_of_lt (Int.fract_lt_one t)⟩,
        ⟨Int.fract_nonneg x, le_of_lt (Int.fract_lt_one x)⟩⟩⟩
    have hle : ‖iteratedFDerivWithin ℝ 0 (fun q => V.vec q - W.vec q) torusFamilyDom p‖ ≤
        ckNorm 0 V W :=
      le_csSup (ckNorm_bddAbove 0 V W) ⟨p, hp, rfl⟩
    rw [h, norm_iteratedFDerivWithin_zero] at hle
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
  · rw [V.zero_outside lam t x hlam, W.zero_outside lam t x hlam]

lemma SmoothTorusFamily.summable_frechetDist (V W : SmoothTorusFamily) :
    Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k * min 1 (ckNorm k V W)) := by
  have hgeom : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (by positivity) (le_min zero_le_one (ckNorm_nonneg k V W)))
    (fun k => ?_) hgeom
  calc (1 / 2 : ℝ) ^ k * min 1 (ckNorm k V W)
      ≤ (1 / 2 : ℝ) ^ k * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
    _ = (1 / 2 : ℝ) ^ k := mul_one _

/-- Complete Fréchet `C^∞` metric space structure on `SmoothTorusFamily`. -/
noncomputable instance : MetricSpace SmoothTorusFamily where
  dist := SmoothTorusFamily.frechetDist
  dist_self V := by
    unfold SmoothTorusFamily.frechetDist
    simp [SmoothTorusFamily.ckNorm_self]
  dist_comm V W := by
    unfold SmoothTorusFamily.frechetDist
    congr 1; funext k; rw [SmoothTorusFamily.ckNorm_comm]
  dist_triangle V W Z := by
    unfold SmoothTorusFamily.frechetDist
    rw [← (SmoothTorusFamily.summable_frechetDist V W).tsum_add
      (SmoothTorusFamily.summable_frechetDist W Z)]
    refine (SmoothTorusFamily.summable_frechetDist V Z).tsum_le_tsum (fun k => ?_)
      ((SmoothTorusFamily.summable_frechetDist V W).add
        (SmoothTorusFamily.summable_frechetDist W Z))
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have htri := SmoothTorusFamily.ckNorm_triangle k V W Z
    have h1 := SmoothTorusFamily.ckNorm_nonneg k V W
    have h2 := SmoothTorusFamily.ckNorm_nonneg k W Z
    rcases le_total 1 (SmoothTorusFamily.ckNorm k V W) with hw | hw
    · calc min 1 (SmoothTorusFamily.ckNorm k V Z) ≤ 1 := min_le_left _ _
        _ ≤ 1 + min 1 (SmoothTorusFamily.ckNorm k W Z) :=
          le_add_of_nonneg_right (le_min zero_le_one h2)
        _ = min 1 (SmoothTorusFamily.ckNorm k V W) + min 1 (SmoothTorusFamily.ckNorm k W Z) := by
          rw [min_eq_left hw]
    · rcases le_total 1 (SmoothTorusFamily.ckNorm k W Z) with hz | hz
      · calc min 1 (SmoothTorusFamily.ckNorm k V Z) ≤ 1 := min_le_left _ _
          _ ≤ min 1 (SmoothTorusFamily.ckNorm k V W) + 1 :=
            le_add_of_nonneg_left (le_min zero_le_one h1)
          _ = min 1 (SmoothTorusFamily.ckNorm k V W) + min 1 (SmoothTorusFamily.ckNorm k W Z) := by
            rw [min_eq_left hz]
      · rw [min_eq_right hw, min_eq_right hz]
        exact le_trans (min_le_right _ _) htri
  eq_of_dist_eq_zero {V W} h := by
    have h0 : (1 / 2 : ℝ) ^ 0 * min 1 (SmoothTorusFamily.ckNorm 0 V W) ≤
        SmoothTorusFamily.frechetDist V W :=
      (SmoothTorusFamily.summable_frechetDist V W).le_tsum 0
        (fun k _ => mul_nonneg (by positivity) (le_min zero_le_one (SmoothTorusFamily.ckNorm_nonneg k V W)))
    rw [h, pow_zero, one_mul] at h0
    have hmin : min 1 (SmoothTorusFamily.ckNorm 0 V W) = 0 :=
      le_antisymm h0 (le_min zero_le_one (SmoothTorusFamily.ckNorm_nonneg 0 V W))
    have hck : SmoothTorusFamily.ckNorm 0 V W = 0 := by
      rcases min_choice 1 (SmoothTorusFamily.ckNorm 0 V W) with h1 | h2
      · linarith [h1.symm.trans hmin]
      · exact h2.symm.trans hmin
    exact SmoothTorusFamily.vec_eq_of_ckNorm_zero hck

/-- Predicate asserting that `P : CircleDeg1Lift` is the lifted time-1 Poincaré return map
to `t = 0` of a smooth torus family `V` with `V.vt > 0` at parameter `lam`. -/
def IsTorusReturnLift (V : SmoothTorusFamily) (lam : ℝ) (P : CircleDeg1Lift) : Prop :=
  ∀ x₀ : ℝ, ∃ x : ℝ → ℝ,
    x 0 = x₀ ∧ x 1 = P x₀ ∧
    ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt x (V.vx lam t (x t) / V.vt lam t (x t)) t

/-- Selected lifted time-1 Poincaré return map of `V` at parameter `lam` (uniquely
determined whenever `V.HasPosT` and `lam ∈ [0, 1]`). -/
noncomputable def torusReturnLift (V : SmoothTorusFamily) (lam : ℝ) : CircleDeg1Lift :=
  letI := Classical.propDecidable
  if h : ∃ P : CircleDeg1Lift, IsTorusReturnLift V lam P then Classical.choose h else 1

/-- Lifted rotation number of `V` at parameter `lam`, defined via Mathlib's
`CircleDeg1Lift.translationNumber`. -/
noncomputable def liftedRotNum (V : SmoothTorusFamily) (lam : ℝ) : ℝ :=
  (torusReturnLift V lam).translationNumber

/-- A smooth torus family has strictly positive `t`-velocity on `[0, 1] × T²`. -/
def SmoothTorusFamily.HasPosT (V : SmoothTorusFamily) : Prop :=
  ∀ lam ∈ Icc (0 : ℝ) 1, ∀ t x : ℝ, 0 < V.vt lam t x

/-- The set `𝒰` of `C^∞` one-parameter torus families with `dt/ds > 0` everywhere on
`[0, 1] × T²` whose lifted rotation number varies with `λ ∈ [0, 1]` (§4). -/
def UTorus : Set SmoothTorusFamily :=
  {V : SmoothTorusFamily |
    V.HasPosT ∧
    ∃ lam₁ ∈ Icc (0 : ℝ) 1, ∃ lam₂ ∈ Icc (0 : ℝ) 1,
      liftedRotNum V lam₁ ≠ liftedRotNum V lam₂}

/-- An irrational number `α ∈ ℝ` satisfies a Diophantine condition of order `β ≥ 0`
(Yoccoz 1984, Introduction, p. 334). -/
def IsDiophantine (α : ℝ) : Prop :=
  Irrational α ∧
    ∃ C > 0, ∃ β : ℝ, 0 ≤ β ∧
      ∀ (p : ℤ) (q : ℕ), 0 < q → C / (q : ℝ) ^ (2 + β) ≤ |α - (p : ℝ) / (q : ℝ)|

/-- A `C^∞` orientation-preserving circle diffeomorphism lift `f : ℝ → ℝ`
(`f ∈ D^∞(𝕋¹)` in Yoccoz's notation). -/
def IsSmoothCircleDiffeoLift (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ (∀ x, f (x + 1) = f x + 1) ∧ (∀ x, 0 < deriv f x)

/-- **External Input (Yoccoz 1984, Corollary in the Introduction, p. 335):**
Every `C^∞` orientation-preserving circle diffeomorphism lift whose lifted translation
number `α` is Diophantine is `C^∞`-conjugate to the rigid translation `u ↦ u + α`. -/
def YoccozSmoothConjugacy : Prop :=
  ∀ (f : CircleDeg1Lift),
    IsSmoothCircleDiffeoLift f →
    IsDiophantine f.translationNumber →
    ∃ h : ℝ → ℝ, IsSmoothCircleDiffeoLift h ∧
      ∀ x : ℝ, h (f x) = h x + f.translationNumber

/-- A periodic point `x` of a circle lift `P` on `ℝ / ℤ` with exact least section period
`q ≥ 1`. -/
def HasLeastSectionPeriod (P : CircleDeg1Lift) (q : ℕ) (x : ℝ) : Prop :=
  0 < q ∧
  (∃ m : ℤ, P^[q] x = x + m) ∧
  ∀ j : ℕ, 0 < j → j < q → ∀ m : ℤ, P^[j] x ≠ x + m

/-- Two points `x, y ∈ ℝ` lie on the same `P`-orbit modulo `ℤ`. -/
def SameCircleOrbit (P : CircleDeg1Lift) (x y : ℝ) : Prop :=
  ∃ (j : ℕ) (m : ℤ), P^[j] x = y + m

/-- A smooth torus family member at parameter `lam` has at least `M` distinct attracting
and `M` distinct repelling hyperbolic periodic orbits of least section period `q`. -/
def HasHyperbolicOrbitsOfPeriod (V : SmoothTorusFamily) (lam : ℝ) (q M : ℕ) : Prop :=
  ∃ P : CircleDeg1Lift, IsTorusReturnLift V lam P ∧
    (∃ attr : Fin M → ℝ,
      (∀ i, HasLeastSectionPeriod P q (attr i)) ∧
      (∀ i, 0 < deriv (P^[q]) (attr i) ∧ deriv (P^[q]) (attr i) < 1) ∧
      (∀ i j, i ≠ j → ¬ SameCircleOrbit P (attr i) (attr j))) ∧
    (∃ repel : Fin M → ℝ,
      (∀ i, HasLeastSectionPeriod P q (repel i)) ∧
      (∀ i, 1 < deriv (P^[q]) (repel i)) ∧
      (∀ i j, i ≠ j → ¬ SameCircleOrbit P (repel i) (repel j)))

section
open scoped Classical

theorem theorem_sec2_rp2_uniform_finiteness
    (S2 RP2 : RealAnalyticSurface)
    (hRP2 : IsStandardRP2 S2 RP2)
    (hSphere : SphereGlobalFiniteness S2) :
    HasUniformFiniteness RP2 := by
  sorry

theorem theorem_sec2_klein_bottle_exact_count
    (T2 K : RealAnalyticSurface)
    (hK : IsStandardKleinBottle T2 K) :
    ∃ F : AnalyticVectorFieldFamily T2.toRealAnalyticManifold K,
      ∀ n : ℕ, 1 ≤ n →
        ∃ p : T2.carrier,
          IsNonsingular (F.eval p) ∧
          {O : Set K.carrier | IsPeriodicOrbit (F.eval p) O}.encard = (n + 1 : ℕ∞) ∧
          (∀ O : Set K.carrier,
            IsPeriodicOrbit (F.eval p) O → IsHyperbolicPeriodicOrbit (F.eval p) O) ∧
          {O : Set K.carrier | IsSeparatingPeriodicOrbit (F.eval p) O}.encard =
            (n - 1 : ℕ∞) := by
  sorry

theorem theorem_sec2_uniform_finiteness_dichotomy
    (S2 RP2 T2 K : RealAnalyticSurface)
    (SigmaG : ∀ g : ℕ, 2 ≤ g → RealAnalyticSurface)
    (NonorH : ∀ h : ℕ, 3 ≤ h → RealAnalyticSurface)
    (hRP2 : IsStandardRP2 S2 RP2)
    (hK : IsStandardKleinBottle T2 K)
    (hSigma : ∀ g (hg : 2 ≤ g), IsStandardBranchedCover T2 g (SigmaG g hg))
    (hNonor : ∀ h (hh : 3 ≤ h), IsStandardBlowup T2 h (NonorH h hh))
    (hSphere : SphereGlobalFiniteness S2)
    (hClass : ClosedSurfaceClassification S2 RP2 T2 K SigmaG NonorH) :
    ∀ S : RealAnalyticSurface,
      (HasUniformFiniteness S ↔
        Nonempty (RealAnalyticDiffeo S.toRealAnalyticManifold S2.toRealAnalyticManifold) ∨
        Nonempty (RealAnalyticDiffeo S.toRealAnalyticManifold RP2.toRealAnalyticManifold)) ∧
      (¬ (Nonempty (RealAnalyticDiffeo S.toRealAnalyticManifold S2.toRealAnalyticManifold) ∨
          Nonempty (RealAnalyticDiffeo S.toRealAnalyticManifold RP2.toRealAnalyticManifold)) →
        ∃ F : AnalyticVectorFieldFamily T2.toRealAnalyticManifold S,
          ∀ N : ℕ, ∃ p : T2.carrier,
            (N : ℕ∞) ≤ {O : Set S.carrier | IsHyperbolicPeriodicOrbit (F.eval p) O}.encard) := by
  sorry

theorem theorem_sec3_separating_multiplicity_bound
    {m : ℕ} (P : RealAnalyticManifold m) [CompactSpace P.carrier]
    (S : RealAnalyticSurface) (_hOrient : S.IsOriented)
    (F : AnalyticVectorFieldFamily P S)
    (Ran M : OMinimalStructure)
    (hThmB : SphereTheoremB Ran M)
    (hOMin : OMinimalStandardProperties M)
    (hSetup : AnalyticSurfaceOminSetup F Ran M) :
    ∃ C : ℕ, ∀ p : P.carrier,
      ∀ s : Finset (Set S.carrier),
        (∀ O ∈ s, IsIsolatedPeriodicOrbit (F.eval p) O ∧
                  IsSeparatingPeriodicOrbit (F.eval p) O) →
        (∑ O ∈ s, orbitMultiplicity (F.eval p) O) ≤ (C : ℕ∞) := by
  sorry

theorem corollary_sec3_one_sided_order_one
    (r : ℝ → ℝ) (hr : AnalyticAt ℝ r 0) (hr0 : r 0 = 0) (hrev : deriv r 0 < 0) :
    analyticOrderAt (fun s => r s - s) 0 = 1 := by
  sorry

theorem corollary_sec3_sphere_rp2_multiplicity_bound
    {m : ℕ} (P : RealAnalyticManifold m) [CompactSpace P.carrier]
    (S2 RP2 : RealAnalyticSurface)
    (hRP2 : IsStandardRP2 S2 RP2)
    (hSphere : SphereGlobalFiniteness S2)
    (hOrient : S2.IsOriented)
    (F_S2 : AnalyticVectorFieldFamily P S2)
    (Ran M : OMinimalStructure)
    (hThmB : SphereTheoremB Ran M)
    (hOMin : OMinimalStandardProperties M)
    (hSetup_S2 : AnalyticSurfaceOminSetup F_S2 Ran M)
    (hEverySep_S2 : ∀ (p : P.carrier) (O : Set S2.carrier),
      IsIsolatedPeriodicOrbit (F_S2.eval p) O → IsSeparatingPeriodicOrbit (F_S2.eval p) O)
    (F_RP2 : AnalyticVectorFieldFamily P RP2)
    (π : S2.carrier → RP2.carrier)
    (hOrbitSplit : ∀ (p : P.carrier) (O : Set RP2.carrier),
      IsIsolatedPeriodicOrbit (F_RP2.eval p) O →
        (∃ r δ, HasTransverseFirstReturn (F_RP2.eval p) O r δ ∧ deriv r 0 < 0) ∨
        (∃ O_tilde : Set S2.carrier,
          IsIsolatedPeriodicOrbit (F_S2.eval p) O_tilde ∧
          π '' O_tilde = O ∧
          orbitMultiplicity (F_RP2.eval p) O ≤ orbitMultiplicity (F_S2.eval p) O_tilde)) :
    (∃ C_S2 : ℕ, ∀ p : P.carrier,
      ∀ s : Finset (Set S2.carrier),
        (∀ O ∈ s, IsIsolatedPeriodicOrbit (F_S2.eval p) O) →
        (∑ O ∈ s, orbitMultiplicity (F_S2.eval p) O) ≤ (C_S2 : ℕ∞)) ∧
    (∃ C_RP2 : ℕ, ∀ p : P.carrier,
      ∀ s : Finset (Set RP2.carrier),
        (∀ O ∈ s, IsIsolatedPeriodicOrbit (F_RP2.eval p) O) →
        (∑ O ∈ s, orbitMultiplicity (F_RP2.eval p) O) ≤ (C_RP2 : ℕ∞)) := by
  sorry

theorem theorem_sec4_torus_generic_growth
    (hYoc : YoccozSmoothConjugacy)
    (M_seq : ℕ → ℕ) (hM : ∀ q, 0 < M_seq q) :
    UTorus.Nonempty ∧ IsOpen UTorus ∧
    ∃ R : Set UTorus,
      R ∈ residual UTorus ∧
      ∀ V ∈ R, ∀ (a b : ℝ), 0 ≤ a → a < b → b ≤ 1 →
        (∃ lam₁ ∈ Ioo a b, ∃ lam₂ ∈ Ioo a b,
          liftedRotNum V.1 lam₁ ≠ liftedRotNum V.1 lam₂) →
        ∀ Q : ℕ, ∃ (q : ℕ) (lam : ℝ),
          Q < q ∧ lam ∈ Ioo a b ∧
          HasHyperbolicOrbitsOfPeriod V.1 lam q (M_seq q) := by
  sorry

theorem corollary_sec4_no_residual_uniform_bound
    (hYoc : YoccozSmoothConjugacy) :
    ¬ ∃ R : Set UTorus, R ∈ residual UTorus ∧
        ∀ V ∈ R, ∃ B : ℕ, ∀ lam ∈ Icc (0 : ℝ) 1, ∀ q M : ℕ,
          HasHyperbolicOrbitsOfPeriod V.1 lam q M → M ≤ B := by
  sorry

end

end SurfaceCycles
end

section
noncomputable section
open Real Set Filter Topology

namespace Periodic

/-- Given LuWords from Lu, Lemma 3.3, fix a sign-changing trigonometric polynomial g. For all sufficiently large d depending on g, each family of x′ = A(t)x³ + B(t)x² has more than d^(c√(log log d)) positive hyperbolic solutions closing after 2π for an absolute c > 0. With A = g one may take B of mean zero. With B = g there is also a hyperbolic solution 1/P above the selected graphs for a positive trigonometric polynomial P. Both coefficients have trigonometric degree at most d. -/
theorem prescribed_coefficient (lu : LuWords) : TrigLower := by
  sorry

/-- A prescribed nonzero trigonometric polynomial of one weak sign allows at most one nonzero 2π-periodic solution in either family when the other coefficient is trigonometric. Choosing its negative attains one. -/
theorem weak_sign {d e : ℕ} {g h : ℝ → ℝ} (hg : Trig d g) (hh : Trig e h)
    (hs : (∀ t, 0 ≤ g t) ∨ (∀ t, g t ≤ 0)) (hn : ∃ t, g t ≠ 0) :
    (∀ x y, x ≠ 0 → y ≠ 0 → Fixed (abel g h) turn x → Fixed (abel g h) turn y → x = y) ∧
    (∀ x y, x ≠ 0 → y ≠ 0 → Fixed (abel h g) turn x → Fixed (abel h g) turn y → x = y) ∧
    Trig d (-g) ∧ Fixed (abel g (-g)) turn 1 ∧ Fixed (abel (-g) g) turn 1 := by
  sorry

/-- When the prescribed coefficient vanishes identically there are no isolated nonzero 2π-periodic solutions, even with an arbitrary function in the other slot. -/
theorem zero_sign (h : ℝ → ℝ) (x : ℝ) (hx : x ≠ 0) :
    ¬Isolated (Fixed (abel (fun _ => 0) h) turn) x ∧
    ¬Isolated (Fixed (abel h (fun _ => 0)) turn) x := by
  sorry

/-- For a scalar polynomial equation of state degree at most n with trigonometric polynomial coefficients of degree at most d, count isolated real solutions closing after 2π. Any selection of N yields at least N nested hyperbolic cycles of least period 2π in any open annulus about the unit circle, in one rigid field of degree at most d+2n+1. The full count is bounded by the rigid Hilbert number in this degree. -/
theorem rigid_cycles : RigidRealization ∧ RigidComparison := by
  sorry

/-- Polynomial expressions in sine and cosine are exactly the ordinary finite real Fourier sums with the same degree cap. -/
theorem fourier_description {d : ℕ} {f : ℝ → ℝ} :
    Trig d f ↔ ∃ a b : Fin (d+1) → ℝ, ∀ t, f t = ∑ j : Fin (d+1),
      (a j * cos ((j.val : ℝ)*t) + b j * sin ((j.val : ℝ)*t)) := by
  sorry

/-- Given LuWords, for all sufficiently large D and any open annulus about the unit circle, a rigid field of degree at most D has more than D^(c√(log log D)) nested hyperbolic cycles of least period 2π in that annulus for an absolute c > 0. -/
theorem nested_growth (lu : LuWords) : RigidLower := by
  sorry

/-- Given UniformFiniteness from OpenAI, Theorem 1.1, scalar polynomial equations of bounded state and trigonometric polynomial degrees have a uniform bound on isolated solutions closing after 2π. -/
theorem uniform_scalar (bound : UniformFiniteness) (n d : ℕ) :
    ∃ B : ℕ, ∀ f, TrigEquation n d f → count (Isolated (Fixed f turn)) ≤ B := by
  sorry

/-- Take N ≥ 2 positive hyperbolic solutions of u′ = A(t)u³ + B(t)u² closing on [0,1], where A and B are real polynomials of degree at most d. A reversible polynomial field of degree at most 3d+19 has a global center with at least N regular orbits of one common period and at least N−1 nondegenerate critical orbits. -/
theorem critical_periods : CenterRealization := by
  sorry

/-- Given LuPolynomial from Lu, Theorem 1.3, for all sufficiently large D a reversible polynomial field of degree at most D has a global center with more than D^(c√(log log D)) nondegenerate critical orbits for an absolute c > 0. -/
theorem critical_growth (lu : LuPolynomial) : CenterLower := by
  sorry

/-- Count isolated closed solutions of k ≥ 3 successive rational equations on [0,1] with numerator and denominator degrees bounded by p and b in weights (1,k). Each denominator must be nonzero along its closed leg, including both tests at each join. Positivity on the full strip [0,1] × ℝ gives the sharper of the two planar bounds. -/
theorem polygon_comparison : PolygonComparison := by
  sorry

/-- Given UniformFiniteness, for fixed k ≥ 3 and fixed (1,k)-weighted numerator and denominator degree bounds, successive rational equations on [0,1] have a uniform bound on isolated closed solutions with nonzero denominators throughout each closed leg. -/
theorem uniform_polygon (bound : UniformFiniteness) (k p b : ℕ) (hk : 3 ≤ k) :
    ∃ M : ℕ, ∀ P B : Fin k → Scalar,
      (∀ i, Deg k p (P i)) → (∀ i, Deg k b (B i)) →
      count (Isolated (PiecewiseClosed P B)) ≤ M := by
  sorry

/-- For k ≥ 3 pieces after splitting and padding, polynomial pieces use affine time and trigonometric pieces of length less than 2π use the tangent half-angle substitution. -/
theorem mixed_pieces {k n d : ℕ} (hk : 3 ≤ k) {A C : Fin k → ℝ} {F : Fin k → Scalar}
    (hab : ∀ i, A i ≤ C i) (hf : ∀ i, MixedExample.Piece n d (A i) (C i) (F i)) :
    count (Isolated (fun x => ∃ v : ℕ → ℝ, v 0 = x ∧ v k = x ∧
      ∀ i : Fin k, ∃ u, Solves (F i) (A i) (C i) u ∧ u (A i) = v i.val ∧
        u (C i) = v (i.val + 1))) ≤ PlanarNumber (k-1+max (2*d+k*n) (k-1+(2*d+2))) := by
  sorry

end Periodic
end
