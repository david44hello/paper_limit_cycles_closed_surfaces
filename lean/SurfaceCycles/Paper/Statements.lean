-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SurfaceCycles.Defs
public import SurfaceCycles.Proofs.Sec2RP2AndDiffeo
public import SurfaceCycles.Proofs.Sec2KleinCount
public import SurfaceCycles.Proofs.Sec2Surfaces
public import SurfaceCycles.Proofs.Sec3OMinimalCore
public import SurfaceCycles.Proofs.Sec3OMinimal
public import SurfaceCycles.Proofs.Sec4TorusBaire

/-!
# Main theorem statements (version 1, Sections 1–4)

*Only Two Closed Surfaces Cap Limit Cycles in Every Compact Analytic Family: the Sphere and the Projective Plane*

This file proves all main theorems and corollaries of Sections 1–4 of version 1 of the
paper over the mathematical definitions in `SurfaceCycles.Defs`, using only Lean's three
standard axioms (`propext`, `Classical.choice`, `Quot.sound`) with all cited external
results and paper-level geometric setups passed explicitly as typed `Prop` hypotheses.

## Claim map (version 1 theorem numbering)

1. **Theorem 1.1 (`thm:surfaces`, Section 2 — Uniform finiteness dichotomy on closed surfaces):**
   - `theorem_sec2_rp2_uniform_finiteness`: lifting through the double cover `S² → ℝP²`
     gives uniform finiteness on `ℝP²` from `SphereGlobalFiniteness S2` (Corollary 1.1 of
     the sphere preprint).
   - `theorem_sec2_klein_bottle_exact_count` (**unconditional, 3 Lean axioms only**):
     explicit compact two-parameter real analytic family on the Klein bottle realizing,
     for every `n ≥ 1`, a nonsingular member with **exact** `n + 1` periodic orbits,
     all hyperbolic, of which **exact** `n - 1` separate the Klein bottle.
   - `theorem_sec2_uniform_finiteness_dichotomy`: full dichotomy across all closed connected
     real analytic surfaces (precisely `S²` and `ℝP²` have uniform finiteness; every other
     closed connected surface admits a compact two-parameter real analytic family with
     unbounded numbers of hyperbolic periodic orbits), given `SphereGlobalFiniteness S2` and
     `ClosedSurfaceClassification`.
2. **Theorem 1.2 (`thm:separating`, Section 3 — Uniform multiplicity bound for separating
   limit cycles on orientable surfaces):**
   - `theorem_sec3_separating_multiplicity_bound`: on any closed connected orientable real
     analytic surface, for any jointly real analytic family over a compact real analytic
     parameter manifold, the sum of the multiplicities of all separating limit cycles in
     each member is bounded by one family-dependent constant, given `SphereTheoremB`,
     `OMinimalStandardProperties`, and `AnalyticSurfaceOminSetup`.
3. **Corollary 3.1 (`cor:multiplicity`, Section 3 — Total multiplicity bound on `S²` and `ℝP²`):**
   - `corollary_sec3_one_sided_order_one` (**unconditional, 3 Lean axioms only**): an
     orientation-reversing real analytic first return on a one-sided periodic orbit has
     displacement vanishing order `1`.
   - `corollary_sec3_sphere_rp2_multiplicity_bound`: bounds the sum of the multiplicities of
     **all** limit cycles in each member on both `S²` (given Jordan separation on `S²` and
     the Section 3 inputs) and `ℝP²` (splitting into one-sided orbits bounded via
     `corollary_sec3_one_sided_order_one` + `theorem_sec2_rp2_uniform_finiteness`, and
     two-sided orbits lifted degree-one to `S²` preserving order).
4. **Theorem 1.3 (`thm:smooth`, Section 4 — Residual arbitrarily fast growth for smooth
   one-parameter torus families):**
   - `theorem_sec4_torus_generic_growth`: for any sequence `M_seq` of positive integers,
     `UTorus` is nonempty and open in the joint `C^∞` topology, and on a residual subset
     of `UTorus`, every parameter interval on which the lifted rotation number varies
     contains members with at least `M_seq q` attracting and `M_seq q` repelling hyperbolic
     periodic orbits of least section period `q` for arbitrarily large `q` (given
     `YoccozSmoothConjugacy`).
   - `corollary_sec4_no_residual_uniform_bound`: taking `M_seq q = q + 1` precludes a
     residual subset of `UTorus` with a uniform bound on simultaneous hyperbolic periodic
     orbits per member.
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff Classical

namespace SurfaceCycles

/-! ## Section 2: Uniform finiteness dichotomy on closed surfaces (Theorem 1.1) -/

/-- **Theorem 1.1 (Positive direction for `ℝP²`):**
Given Corollary 1.1 of the sphere preprint (`SphereGlobalFiniteness S2`), every compact
jointly real analytic family on the real projective plane `ℝP²` admits a uniform bound
on the number of isolated periodic orbit images. -/
theorem theorem_sec2_rp2_uniform_finiteness
    (S2 RP2 : RealAnalyticSurface)
    (hRP2 : IsStandardRP2 S2 RP2)
    (hSphere : SphereGlobalFiniteness S2) :
    HasUniformFiniteness RP2 :=
  theorem_sec2_rp2_uniform_finiteness_proof S2 RP2 hRP2 hSphere

/-- **Theorem 1.1 / Section 2.1 (Exact Klein bottle realization — unconditional):**
On the standard Klein bottle `K` (with compact real analytic 2-torus parameter space `T2`),
there exists a jointly real analytic two-parameter family `F` such that for every `n ≥ 1`,
there is a parameter `p` where `F.eval p` is nonsingular, has **exact** `n + 1` periodic
orbits, all of which are hyperbolic, and **exact** `n - 1` of which separate `K`. -/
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
            (n - 1 : ℕ∞) :=
  theorem_sec2_klein_bottle_exact_count_proof T2 K hK

/-- **Theorem 1.1 (Uniform finiteness dichotomy on closed surfaces):**
Given Corollary 1.1 of the sphere preprint and the classification of closed connected
real analytic surfaces into the standard real analytic models `S²`, `ℝP²`, `T²`, `K`,
`Σ_g` (`g ≥ 2`), and `N_h` (`h ≥ 3`):
1. A closed connected real analytic surface `S` has the uniform finiteness property if
   and only if `S` is real-analytically diffeomorphic to `S²` or `ℝP²`.
2. On every other closed connected real analytic surface `S`, there exists a jointly real
   analytic two-parameter family over the compact parameter torus `T2` with unbounded
   numbers of hyperbolic periodic orbits. -/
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
            (N : ℕ∞) ≤ {O : Set S.carrier | IsHyperbolicPeriodicOrbit (F.eval p) O}.encard) :=
  theorem_sec2_uniform_finiteness_dichotomy_proof
    S2 RP2 T2 K SigmaG NonorH hRP2 hK hSigma hNonor hSphere hClass

/-! ## Section 3: Separating limit cycles and multiplicities (Theorem 1.2 & Corollary 3.1) -/

/-- **Theorem 1.2 (Uniform multiplicity bound for separating limit cycles):**
On any closed connected orientable real analytic surface `S` and any jointly real analytic
family `F` over a compact real analytic parameter manifold `P`, given Theorem B of the
sphere preprint (`SphereTheoremB Ran M`), standard o-minimal properties
(`OMinimalStandardProperties M`), and the Section 3 geometric setup
(`AnalyticSurfaceOminSetup F Ran M`), the sum of the multiplicities of all separating limit
cycles in each member is bounded by one constant depending only on the family. -/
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
        (∑ O ∈ s, orbitMultiplicity (F.eval p) O) ≤ (C : ℕ∞) :=
  theorem_sec3_separating_multiplicity_bound_proof P S F Ran M hThmB hOMin hSetup

/-- **Corollary 3.1 (One-sided order-one lemma on `ℝP²` — unconditional):**
For an orientation-reversing real analytic first-return germ `r` (`r 0 = 0`, `deriv r 0 < 0`),
the displacement `s ↦ r s - s` has vanishing order exactly `1`. -/
theorem corollary_sec3_one_sided_order_one
    (r : ℝ → ℝ) (hr : AnalyticAt ℝ r 0) (hr0 : r 0 = 0) (hrev : deriv r 0 < 0) :
    analyticOrderAt (fun s => r s - s) 0 = 1 :=
  corollary_sec3_one_sided_order_one_proof r hr hr0 hrev

/-- **Corollary 3.1 (Full multiplicity sum bound on `S²` and `ℝP²`):**
1. **Sphere (`S²`):** Given Jordan separation of every periodic orbit on `S²` and the
   Section 3 inputs `(Ran, M, hThmB, hOMin, hSetup)`, there is a constant bounding the sum
   of the multiplicities of **all** limit cycles in each member of `F_S2`.
2. **Projective plane (`ℝP²`):** Given `IsStandardRP2 S2 RP2`, `SphereGlobalFiniteness S2`,
   a sphere family `F_S2` satisfying the sphere inputs, a common projection `π : S2 → RP2`,
   and the explicit orbit-split hypothesis `hOrbitSplit` (asserting that every limit cycle of
   `F_RP2.eval p` either admits an orientation-reversing analytic transverse first return or
   admits an isolated periodic orbit `O_tilde` of `F_S2.eval p` with `π '' O_tilde = O` and
   `orbitMultiplicity (F_RP2.eval p) O ≤ orbitMultiplicity (F_S2.eval p) O_tilde`, supplied
   in the paper by a degree-one lift), there is a constant bounding the sum of the
   multiplicities of **all** limit cycles in each member of `F_RP2`. -/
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
  obtain ⟨C_S2, hC_S2⟩ := theorem_sec3_separating_multiplicity_bound P S2 hOrient F_S2 Ran M hThmB hOMin hSetup_S2
  have hS2_all : ∀ p : P.carrier, ∀ s : Finset (Set S2.carrier),
      (∀ O ∈ s, IsIsolatedPeriodicOrbit (F_S2.eval p) O) →
      (∑ O ∈ s, orbitMultiplicity (F_S2.eval p) O) ≤ (C_S2 : ℕ∞) := fun p s hs =>
    hC_S2 p s fun O hO => ⟨hs O hO, hEverySep_S2 p O (hs O hO)⟩
  refine ⟨⟨C_S2, hS2_all⟩, ?_⟩
  obtain ⟨N_RP2, hN_RP2⟩ := theorem_sec2_rp2_uniform_finiteness S2 RP2 hRP2 hSphere m P ‹CompactSpace P.carrier› F_RP2
  refine ⟨N_RP2 + C_S2, fun p s hs => ?_⟩
  let oneSided : Set RP2.carrier → Prop := fun O =>
    ∃ r δ, HasTransverseFirstReturn (F_RP2.eval p) O r δ ∧ deriv r 0 < 0
  let s₁ : Finset (Set RP2.carrier) := s.filter oneSided
  let s₂ : Finset (Set RP2.carrier) := s.filter (fun O => ¬ oneSided O)
  have hsplit_sum : (∑ O ∈ s, orbitMultiplicity (F_RP2.eval p) O) =
      (∑ O ∈ s₁, orbitMultiplicity (F_RP2.eval p) O) +
      (∑ O ∈ s₂, orbitMultiplicity (F_RP2.eval p) O) :=
    (Finset.sum_filter_add_sum_filter_not s oneSided _).symm
  -- (1) Bound one-sided cycles: each has multiplicity ≤ 1, and at most `N_RP2` of them exist!
  have hs₁_le : (∑ O ∈ s₁, orbitMultiplicity (F_RP2.eval p) O) ≤ (N_RP2 : ℕ∞) := by
    have hmult1 : ∀ O ∈ s₁, orbitMultiplicity (F_RP2.eval p) O ≤ (1 : ℕ∞) := by
      intro O hO
      obtain ⟨r, δ, hret, hrev⟩ := (Finset.mem_filter.mp hO).2
      have ⟨_, δ', hδ'_pos, _, hr_an_on, hr0, _, _⟩ := hret
      have hr_an : AnalyticAt ℝ r 0 := hr_an_on 0 ⟨neg_lt_zero.mpr hδ'_pos, hδ'_pos⟩
      have hord : analyticOrderAt (fun x => r x - x) 0 = 1 :=
        corollary_sec3_one_sided_order_one r hr_an hr0 hrev
      calc orbitMultiplicity (F_RP2.eval p) O
          ≤ analyticOrderAt (fun x => r x - x) 0 := sInf_le ⟨r, δ, hret, rfl⟩
        _ = 1 := hord
    have hs₁_card : (s₁.card : ℕ∞) ≤ (N_RP2 : ℕ∞) := by
      have hsub : (s₁ : Set (Set RP2.carrier)) ⊆
          {O : Set RP2.carrier | IsIsolatedPeriodicOrbit (F_RP2.eval p) O} :=
        fun O hO => hs O (Finset.mem_filter.mp hO).1
      calc (s₁.card : ℕ∞) = (s₁ : Set (Set RP2.carrier)).encard := (Set.encard_coe_eq_coe_finsetCard s₁).symm
        _ ≤ _ := Set.encard_le_encard hsub
        _ ≤ (N_RP2 : ℕ∞) := hN_RP2 p
    calc (∑ O ∈ s₁, orbitMultiplicity (F_RP2.eval p) O)
        ≤ ∑ _O ∈ s₁, (1 : ℕ∞) := Finset.sum_le_sum hmult1
      _ = (s₁.card : ℕ∞) := by simp [Finset.sum_const]
      _ ≤ (N_RP2 : ℕ∞) := hs₁_card
  -- (2) Bound two-sided cycles by choosing one degree-one lift per cycle and applying `hS2_all`!
  have hs₂_le : (∑ O ∈ s₂, orbitMultiplicity (F_RP2.eval p) O) ≤ (C_S2 : ℕ∞) := by
    have hex_lift : ∀ O : Set RP2.carrier, O ∈ s₂ →
        ∃ O_tilde : Set S2.carrier,
          IsIsolatedPeriodicOrbit (F_S2.eval p) O_tilde ∧
          π '' O_tilde = O ∧
          orbitMultiplicity (F_RP2.eval p) O ≤ orbitMultiplicity (F_S2.eval p) O_tilde := by
      intro O hO
      have hmem := Finset.mem_filter.mp hO
      rcases hOrbitSplit p O (hs O hmem.1) with h1 | h2
      · exact absurd h1 hmem.2
      · exact h2
    let lift : Set RP2.carrier → Set S2.carrier := fun O =>
      if h : O ∈ s₂ then Classical.choose (hex_lift O h) else ∅
    have hlift_spec : ∀ O (hO : O ∈ s₂),
        IsIsolatedPeriodicOrbit (F_S2.eval p) (lift O) ∧
        π '' (lift O) = O ∧
        orbitMultiplicity (F_RP2.eval p) O ≤ orbitMultiplicity (F_S2.eval p) (lift O) := fun O hO => by
      have hdef : lift O = Classical.choose (hex_lift O hO) := by simp [lift, hO]
      rw [hdef]; exact Classical.choose_spec (hex_lift O hO)
    have hlift_inj : Set.InjOn lift (s₂ : Set (Set RP2.carrier)) := by
      intro O₁ hO₁ O₂ hO₂ heq
      have h1 := (hlift_spec O₁ hO₁).2.1
      have h2 := (hlift_spec O₂ hO₂).2.1
      rw [← h1, ← h2, heq]
    calc (∑ O ∈ s₂, orbitMultiplicity (F_RP2.eval p) O)
        ≤ ∑ O ∈ s₂, orbitMultiplicity (F_S2.eval p) (lift O) :=
          Finset.sum_le_sum fun O hO => (hlift_spec O hO).2.2
      _ = ∑ O_tilde ∈ s₂.image lift, orbitMultiplicity (F_S2.eval p) O_tilde :=
          (Finset.sum_image hlift_inj).symm
      _ ≤ (C_S2 : ℕ∞) := hS2_all p (s₂.image lift) (fun O_tilde hO => by
          rcases Finset.mem_image.mp hO with ⟨O, hO_mem, rfl⟩
          exact (hlift_spec O hO_mem).1)
  rw [hsplit_sum]
  calc (∑ O ∈ s₁, orbitMultiplicity (F_RP2.eval p) O) +
        (∑ O ∈ s₂, orbitMultiplicity (F_RP2.eval p) O)
      ≤ (N_RP2 : ℕ∞) + (C_S2 : ℕ∞) := add_le_add hs₁_le hs₂_le
    _ = ((N_RP2 + C_S2 : ℕ) : ℕ∞) := by push_cast; rfl

/-! ## Section 4: Residual arbitrarily fast growth for smooth torus families (Theorem 1.3) -/

/-- **Theorem 1.3 (Residual arbitrarily fast growth on the torus):**
Fix any sequence `M_seq` of positive integers. Assuming Yoccoz's smooth circle conjugacy
theorem (`YoccozSmoothConjugacy`):
1. `UTorus` is nonempty and open in the joint `C^∞` topology on `SmoothTorusFamily`.
2. There is a residual subset `R ∈ residual UTorus` such that for every `V ∈ R`, every
   open parameter subinterval `(a, b) ⊆ [0, 1]` on which `liftedRotNum V.1` varies, and
   every threshold `Q : ℕ`, there exist `q > Q` and `lam ∈ (a, b)` for which `V.1` at
   `lam` has at least `M_seq q` attracting and `M_seq q` repelling hyperbolic periodic
   orbits of least section period `q`. -/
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
          HasHyperbolicOrbitsOfPeriod V.1 lam q (M_seq q) :=
  theorem_sec4_torus_generic_growth_proof hYoc M_seq hM

/-- **Section 4 (Closing observation — no residual uniformly bounded subset):**
Taking `M_seq q = q + 1` precludes any residual subset of `UTorus` on which every family
admits a uniform bound on the simultaneous number of hyperbolic periodic orbits of a given
period per member. -/
theorem corollary_sec4_no_residual_uniform_bound
    (hYoc : YoccozSmoothConjugacy) :
    ¬ ∃ R : Set UTorus, R ∈ residual UTorus ∧
        ∀ V ∈ R, ∃ B : ℕ, ∀ lam ∈ Icc (0 : ℝ) 1, ∀ q M : ℕ,
          HasHyperbolicOrbitsOfPeriod V.1 lam q M → M ≤ B :=
  corollary_sec4_no_residual_uniform_bound_proof hYoc

end SurfaceCycles
