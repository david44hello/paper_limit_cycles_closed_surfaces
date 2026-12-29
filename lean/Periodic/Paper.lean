-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Dependency
public import Periodic.CenterTheorem
public import Periodic.AbelTheorem
public import Periodic.PolygonTheorem
public import Periodic.LegAnalytic
public import Periodic.LiftAnalytic
public import Periodic.Forcing
public import Periodic.Isolation
public import Periodic.NearHit
public import Periodic.Paths
public import Periodic.OneSign
public import Periodic.ZeroSign
public import Periodic.MixedExample
public import Periodic.Fourier
@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Periodic

private theorem analytic_ivp : AnalyticIVP :=
  liftAnalytic analytic_ode forcing_formula Stability.first_variation

private theorem simple_section : SimpleSection :=
  Isolation.isolation (section_hit follows_paths)

/-- For a scalar polynomial equation of state degree at most n with trigonometric polynomial coefficients of degree at most d, count isolated real solutions closing after 2π. Any selection of N yields at least N nested hyperbolic cycles of least period 2π in any open annulus about the unit circle, in one rigid field of degree at most d+2n+1. The full count is bounded by the rigid Hilbert number in this degree. -/
theorem rigid_cycles : RigidRealization ∧ RigidComparison :=
  rigid_theorem analytic_ivp simple_section

/-- Count isolated closed solutions of k ≥ 3 successive rational equations on [0,1] with numerator and denominator degrees bounded by p and b in weights (1,k). Each denominator must be nonzero along its closed leg, including both tests at each join. Positivity on the full strip [0,1] × ℝ gives the sharper of the two planar bounds. -/
theorem polygon_comparison : PolygonComparison :=
  polygon_theorem (legAnalytic analytic_ode forcing_formula) Stability.first_variation simple_section

/-- Given LuWords from Lu, Lemma 3.3, fix a sign-changing trigonometric polynomial g. For all sufficiently large d depending on g, each family of x′ = A(t)x³ + B(t)x² has more than d^(c√(log log d)) positive hyperbolic solutions closing after 2π for an absolute c > 0. With A = g one may take B of mean zero. With B = g there is also a hyperbolic solution 1/P above the selected graphs for a positive trigonometric polynomial P. Both coefficients have trigonometric degree at most d. -/
theorem prescribed_coefficient (lu : LuWords) : TrigLower :=
  trigonometric_lower analytic_ivp Stability.first_variation lu

/-- Given LuWords, for all sufficiently large D and any open annulus about the unit circle, a rigid field of degree at most D has more than D^(c√(log log D)) nested hyperbolic cycles of least period 2π in that annulus for an absolute c > 0. -/
theorem nested_growth (lu : LuWords) : RigidLower :=
  rigid_lower rigid_cycles.1 (prescribed_coefficient lu)

/-- Take N ≥ 2 positive hyperbolic solutions of u′ = A(t)u³ + B(t)u² closing on [0,1], where A and B are real polynomials of degree at most d. A reversible polynomial field of degree at most 3d+19 has a global center with at least N regular orbits of one common period and at least N−1 nondegenerate critical orbits. -/
theorem critical_periods : CenterRealization :=
  center_realization analytic_ode

/-- Given LuPolynomial from Lu, Theorem 1.3, for all sufficiently large D a reversible polynomial field of degree at most D has a global center with more than D^(c√(log log D)) nondegenerate critical orbits for an absolute c > 0. -/
theorem critical_growth (lu : LuPolynomial) : CenterLower :=
  center_lower lu critical_periods

/-- Given UniformFiniteness from OpenAI, Theorem 1.1, scalar polynomial equations of bounded state and trigonometric polynomial degrees have a uniform bound on isolated solutions closing after 2π. -/
theorem uniform_scalar (bound : UniformFiniteness) (n d : ℕ) :
    ∃ B : ℕ, ∀ f, TrigEquation n d f → count (Isolated (Fixed f turn)) ≤ B :=
  scalar_uniform bound rigid_cycles.2 n d

/-- Given UniformFiniteness, for fixed k ≥ 3 and fixed (1,k)-weighted numerator and denominator degree bounds, successive rational equations on [0,1] have a uniform bound on isolated closed solutions with nonzero denominators throughout each closed leg. -/
theorem uniform_polygon (bound : UniformFiniteness) (k p b : ℕ) (hk : 3 ≤ k) :
    ∃ M : ℕ, ∀ P B : Fin k → Scalar,
      (∀ i, Deg k p (P i)) → (∀ i, Deg k b (B i)) →
      count (Isolated (PiecewiseClosed P B)) ≤ M :=
  polygon_uniform bound polygon_comparison k p b hk

/-- A prescribed nonzero trigonometric polynomial of one weak sign allows at most one nonzero 2π-periodic solution in either family when the other coefficient is trigonometric. Choosing its negative attains one. -/
theorem weak_sign {d e : ℕ} {g h : ℝ → ℝ} (hg : Trig d g) (hh : Trig e h)
    (hs : (∀ t, 0 ≤ g t) ∨ (∀ t, g t ≤ 0)) (hn : ∃ t, g t ≠ 0) :
    (∀ x y, x ≠ 0 → y ≠ 0 → Fixed (abel g h) turn x → Fixed (abel g h) turn y → x = y) ∧
    (∀ x y, x ≠ 0 → y ≠ 0 → Fixed (abel h g) turn x → Fixed (abel h g) turn y → x = y) ∧
    Trig d (-g) ∧ Fixed (abel g (-g)) turn 1 ∧ Fixed (abel (-g) g) turn 1 :=
  ⟨OneSign.cubic_unique hg hs hn hh,OneSign.quadratic_unique hg hs hn hh,OneSign.attained hg⟩

/-- When the prescribed coefficient vanishes identically there are no isolated nonzero 2π-periodic solutions, even with an arbitrary function in the other slot. -/
theorem zero_sign (h : ℝ → ℝ) (x : ℝ) (hx : x ≠ 0) :
    ¬Isolated (Fixed (abel (fun _ => 0) h) turn) x ∧
    ¬Isolated (Fixed (abel h (fun _ => 0)) turn) x :=
  ⟨ZeroSign.not_isolated_fixed_zero_left h x hx,ZeroSign.not_isolated_fixed_zero_right h x hx⟩

/-- For k ≥ 3 pieces after splitting and padding, polynomial pieces use affine time and trigonometric pieces of length less than 2π use the tangent half-angle substitution. -/
theorem mixed_pieces {k n d : ℕ} (hk : 3 ≤ k) {A C : Fin k → ℝ} {F : Fin k → Scalar}
    (hab : ∀ i, A i ≤ C i) (hf : ∀ i, MixedExample.Piece n d (A i) (C i) (F i)) :
    count (Isolated (fun x => ∃ v : ℕ → ℝ, v 0 = x ∧ v k = x ∧
      ∀ i : Fin k, ∃ u, Solves (F i) (A i) (C i) u ∧ u (A i) = v i.val ∧
        u (C i) = v (i.val + 1))) ≤ PlanarNumber (k-1+max (2*d+k*n) (k-1+(2*d+2))) := by
  obtain ⟨P,B,hp,hb,hpos,he⟩ := MixedExample.mixed_list hab hf
  have h := (polygon_comparison k (2*d+k*n) (2*d+2) hk P B hp hb).2 (fun i t _ => hpos i t)
  rw [funext fun x => propext (he x)] at h
  exact h

/-- Polynomial expressions in sine and cosine are exactly the ordinary finite real Fourier sums with the same degree cap. -/
theorem fourier_description {d : ℕ} {f : ℝ → ℝ} :
    Trig d f ↔ ∃ a b : Fin (d+1) → ℝ, ∀ t, f t = ∑ j : Fin (d+1),
      (a j * cos ((j.val : ℝ)*t) + b j * sin ((j.val : ℝ)*t)) :=
  Fourier.trig_iff_fourier

end Periodic
