-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Sections
public import Periodic.Oval
public import Periodic.PiecewiseShift
public import Periodic.SectionRay
@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Periodic

namespace PolygonFlow
open Periodic.Polygon PolygonData Rays Oval Sections

variable {k : ℕ}

abbrev System (k : ℕ) := Fin k → Scalar
abbrev Region (k : ℕ) := Fin k → ℝ → ℝ → Prop

def Connects (f : System k) (U : Region k) (x y : ℝ) : Prop :=
  ∃ (v : ℕ → ℝ) (u : Fin k → ℝ → ℝ), v 0 = x ∧ v k = y ∧
    ∀ i : Fin k, u i 0 = v i.val ∧ u i 1 = v (i.val + 1) ∧
      (∀ t ∈ Icc (0:ℝ) 1, U i t (u i t)) ∧ Solves (f i) 0 1 (u i)

def SimpleReturn (f : System k) (U : Region k) (x : ℝ) : Prop :=
  ∃ R : ℝ → ℝ, R x = x ∧ (∀ᶠ z in 𝓝 x, Connects f U z (R z)) ∧
    ∃ m : ℝ, HasDerivAt R m x ∧ m ≠ 1

def Regular (f : System k) (U : Region k) : Prop :=
  ∀ i, ∀ t ∈ Icc (0:ℝ) 1, ∀ x, U i t x →
    ContDiffAt ℝ 2 (Function.uncurry (f i)) (t,x) ∧
    ∀ᶠ z : Plane in 𝓝[Icc (0:ℝ) 1 ×ˢ univ] (t,x), U i z.1 z.2

/-- Uniform local bounds in a neighborhood of each point of the old domain,
and joint convergence of the value and spatial derivative off the joins. -/
def Approaches (f : System k) (U : Region k) (g : ℝ → System k) (V : ℝ → Region k) : Prop :=
  Regular f U ∧
  (∀ i, ∀ t ∈ Icc (0:ℝ) 1, ∀ x, U i t x →
    ∃ C : ℝ, 0 < C ∧
    ∀ᶠ p in 𝓝[>] (0:ℝ) ×ˢ 𝓝[Icc (0:ℝ) 1 ×ˢ (univ : Set ℝ)] (t,x),
      V p.1 i p.2.1 p.2.2 ∧ ContDiffAt ℝ 2 (Function.uncurry (g p.1 i)) p.2 ∧
      |g p.1 i p.2.1 p.2.2| ≤ C ∧ |deriv (g p.1 i p.2.1) p.2.2| ≤ C ∧
      |deriv (deriv (g p.1 i p.2.1)) p.2.2| ≤ C) ∧
  (∀ i, ∀ t ∈ Ioo (0:ℝ) 1, ∀ x, U i t x →
    Tendsto (fun p : ℝ × ℝ => g p.1 i t p.2) (𝓝[>] (0:ℝ) ×ˢ 𝓝 x) (𝓝 (f i t x)) ∧
    Tendsto (fun p : ℝ × ℝ => deriv (g p.1 i t) p.2) (𝓝[>] (0:ℝ) ×ˢ 𝓝 x)
      (𝓝 (deriv (f i t) x)))

/-- Local continuous dependence of transition maps and their first
variations on a fixed finite subdivision. -/
def ReturnDependence : Prop :=
  ∀ {k : ℕ} (f : System k) (U : Region k) (g : ℝ → System k) (V : ℝ → Region k),
    Approaches f U g V → ∀ (x : ℝ) (R : ℝ → ℝ), (∀ᶠ z in 𝓝 x, Connects f U z (R z)) →
      ∃ E : ℝ → ℝ → ℝ,
      (∀ᶠ p in 𝓝[>] (0:ℝ) ×ˢ 𝓝 x, Connects (g p.1) (V p.1) p.2 (E p.1 p.2) ∧
        DifferentiableAt ℝ (E p.1) p.2) ∧
      (∀ᶠ z in 𝓝 x, Tendsto (fun h => E h z) (𝓝[>] (0:ℝ)) (𝓝 (R z))) ∧
      Tendsto (fun p : Plane => deriv (E p.1) p.2) (𝓝[>] (0:ℝ) ×ˢ 𝓝 x) (𝓝 (deriv R x))

def plain (P B : System k) : System k := fun i t u => P i t u / B i t u

def incident (F : Frame k) (B C : System k) : Region k :=
  fun i t x => Corner.IncidentPositive F.L F.s B C (F.p i t,x)

def oval (F : Frame k) (P B C : System k) (δ : ℝ) : System k :=
  fun i t x => dot (alpha F.L F.s P B C (z F i δ t) x) (deriv (z F i δ) t)

def onOval (F : Frame k) (B C : System k) (δ : ℝ) : Region k :=
  fun i t x => δ ∈ Ioo 0 (rayWidth k ^ k) ∧ 0 < D F.L F.s B C (z F i δ t) x

def zd (F : Frame k) (i : Fin k) (h t : ℝ) := deriv (fun r => z F i r t) h

def lifted (F : Frame k) (P B C : System k) (δ ε : ℝ) : System k :=
  fun i t x =>
    let h := δ+ε*x
    liftSlope ε (alpha F.L F.s P B C (z F i h t) x) (deriv (z F i h) t) (zd F i h t)

def onLift (F : Frame k) (P B C : System k) (δ ε : ℝ) : Region k :=
  fun i t x =>
    let h := δ+ε*x
    onOval F B C h i t x ∧ 0 < liftDenom ε (alpha F.L F.s P B C (z F i h t) x) (zd F i h t)

end PolygonFlow

end Periodic
