# A route through the proofs
<!-- version 1.00 · 2026-12-29 · Dave Goel · Only Two Closed Surfaces Cap Limit Cycles -->

Begin with [the claim map](CLAIM_MAP.tsv), [the axiom report](AUDIT.md), and the two statement and definition pairs:
- Sections 1–4 (`SurfaceCycles`): [SurfaceCycles/Paper/Statements.lean](SurfaceCycles/Paper/Statements.lean) and [SurfaceCycles/Defs.lean](SurfaceCycles/Defs.lean).
- Sections 5–7 and Appendix A (`Periodic`): [Periodic/Paper.lean](Periodic/Paper.lean) and [Periodic/Defs.lean](Periodic/Defs.lean).

Comments in the library files are short guides to the code; the Lean statement is what counts.

Theorem numbers and section references follow version 1 of *Only Two Closed Surfaces Cap Limit Cycles in Every Compact Analytic Family: the Sphere and the Projective Plane* (Zenodo v1: [doi:10.5281/zenodo.25747250](https://doi.org/10.5281/zenodo.25747250); all versions: [doi:10.5281/zenodo.25747249](https://doi.org/10.5281/zenodo.25747249)).

---

## Part I — Closed surfaces (`SurfaceCycles`, Sections 1–4)

### Definitions and explicit inputs (`SurfaceCycles/Defs.lean`)

`SurfaceCycles/Defs.lean` defines real analytic manifolds and closed connected real analytic surfaces (`RealAnalyticManifold`, `RealAnalyticSurface`), jointly real analytic vector field families (`AnalyticVectorField`, `AnalyticVectorFieldFamily`), integral curves, periodic orbits, isolated periodic orbits (limit cycles), regular analytic transverse first returns (`HasTransverseFirstReturn`), hyperbolic periodic orbits, separating periodic orbits, vanishing-order multiplicity (`orbitMultiplicity`), and `HasUniformFiniteness`. It also defines the standard real analytic models (`IsStandardSphere2`, `IsStandardRP2`, `IsStandardKleinBottle`, `IsStandardBranchedCover`, `IsStandardBlowup`), the Section 3 o-minimal interface (`OMinimalStructure`, `SphereTheoremB`, `OMinimalStandardProperties`, `AnalyticSurfaceOminSetup`), and the Section 4 joint `C^∞` Fréchet space (`SmoothTorusFamily`, `UTorus`, `torusReturnLift`, `liftedRotNum`, `HasHyperbolicOrbitsOfPeriod`, `YoccozSmoothConjugacy`).

### Section 2 — Uniform finiteness dichotomy (Theorem 1.1)

- [Sec2RP2AndDiffeo.lean](SurfaceCycles/Proofs/Sec2RP2AndDiffeo.lean): proves diffeomorphism invariance of `HasUniformFiniteness` and lifts any compact real analytic family on `ℝP²` through the double cover `S² → ℝP²` to deduce uniform finiteness on `ℝP²` from `SphereGlobalFiniteness S2` (`theorem_sec2_rp2_uniform_finiteness`).
- [Sec2KleinAnalysis.lean](SurfaceCycles/Proofs/Sec2KleinAnalysis.lean), [Sec2KleinODE.lean](SurfaceCycles/Proofs/Sec2KleinODE.lean), [Sec2KleinAnalyticReturn.lean](SurfaceCycles/Proofs/Sec2KleinAnalyticReturn.lean), and [Sec2KleinCount.lean](SurfaceCycles/Proofs/Sec2KleinCount.lean): unconditionally construct the compact two-parameter real analytic family on the Klein bottle (`theorem_sec2_klein_bottle_exact_count`) realizing, for every `n ≥ 1`, a nonsingular member with exact `n + 1` periodic orbits, all hyperbolic, of which exact `n - 1` separate the Klein bottle.
- [Sec2Surfaces.lean](SurfaceCycles/Proofs/Sec2Surfaces.lean): uses the `T²` family from [Sec2KleinCount.lean](SurfaceCycles/Proofs/Sec2KleinCount.lean), constructs the two-parameter real analytic families with unbounded hyperbolic periodic orbit counts on branched covers `Σ_g` (`g ≥ 2`) and real blow-ups `N_h` (`h ≥ 3`), and combines them with `SphereGlobalFiniteness S2` and `ClosedSurfaceClassification` (`theorem_sec2_uniform_finiteness_dichotomy`). Note the explicit scope boundary: `ClosedSurfaceClassification` assumes that the supplied standard real analytic models exhaust all closed connected real analytic surfaces up to real analytic diffeomorphism.

### Section 3 — Separating multiplicities and total bounds (Theorem 1.2 & Corollary 3.1)

- [Sec3OMinimalCore.lean](SurfaceCycles/Proofs/Sec3OMinimalCore.lean): proves unconditionally that an orientation-reversing real analytic first-return germ (`r 0 = 0`, `deriv r 0 < 0`) has displacement vanishing order `1` (`corollary_sec3_one_sided_order_one`), plus the logarithmic-derivative vanishing-order limit and o-minimal 1D integer finiteness lemmas.
- [Sec3OMinimal.lean](SurfaceCycles/Proofs/Sec3OMinimal.lean): proves `theorem_sec3_separating_multiplicity_bound` from `SphereTheoremB Ran M`, `OMinimalStandardProperties M`, and `AnalyticSurfaceOminSetup F Ran M`. Lean proves single transverse crossing, bounded piece count `L`, definability of cyclic `≤ L`-piece orbit chains via `SphereTheoremB`, definability and isolation of lexicographically minimal representatives, uniform count `N₀`, non-identity (finite order) of isolated return germs, the logarithmic-derivative order limit, 1D o-minimal finiteness, and the uniform total multiplicity sum bound. Note the explicit scope boundary: `AnalyticSurfaceOminSetup` supplies as input the consistent crossing sides, Grauert embedding, finite coordinate-box `C¹` cell decomposition with both directions of the orbit-chain correspondence, local flow-box isolation, and the `M`-definable family of analytic first-return germs (which are argued geometrically in Section 3 of the paper; in the cited application `Ran` is the globally subanalytic structure and `M` is its o-minimal expansion).
- [Statements.lean](SurfaceCycles/Paper/Statements.lean): proves `corollary_sec3_sphere_rp2_multiplicity_bound` on `S²` (via Theorem 1.2 and Jordan separation on `S²`) and on `ℝP²` (splitting any finite selection into one-sided orbits bounded by `corollary_sec3_one_sided_order_one` + `theorem_sec2_rp2_uniform_finiteness`, and two-sided orbits mapped injectively into `S²`). Note the explicit scope boundary: the orbit-split hypothesis `hOrbitSplit` takes a common projection `π`, orbit image equality `π '' O_tilde = O`, and the multiplicity comparison `orbitMultiplicity (F_RP2.eval p) O ≤ orbitMultiplicity (F_S2.eval p) O_tilde` for two-sided orbits as inputs (supplied in the paper by a degree-one lift).

### Section 4 — Smooth torus families (Theorem 1.3 & closing observation)

- [Sec4CirclePert.lean](SurfaceCycles/Proofs/Sec4CirclePert.lean), [Sec4TorusODE.lean](SurfaceCycles/Proofs/Sec4TorusODE.lean), and [Sec4TorusBaire.lean](SurfaceCycles/Proofs/Sec4TorusBaire.lean): prove completeness of `SmoothTorusFamily`, `BaireSpace UTorus`, global smooth ODE flows and `C¹`-continuity of return lifts, `C⁰`-continuity of translation number, openness of `UHyp`, density of `UHyp` in `VVar` via `YoccozSmoothConjugacy`, Diophantine density, and a 2-step explicit `C^∞` bump ODE perturbation, and the Baire category intersection (`theorem_sec4_torus_generic_growth`, `corollary_sec4_no_residual_uniform_bound`). Only the cited Yoccoz theorem (`YoccozSmoothConjugacy`) is assumed.

---

## Part II — Superpolynomial growth and comparisons (`Periodic`, Sections 5–7 and Appendix A)

No step of the paper’s own argument is assumed in `Periodic`. Every conditional statement in `Periodic` depends solely on one of three cited external results (`LuWords`, `LuPolynomial`, or `UniformFiniteness`).

### What the counts mean (`Periodic/Defs.lean`)

`Many p N` selects `N` distinct objects satisfying `p`, and `count p` is the supremum of all such `N` in `ℕ∞`. Scalar counts distinguish initial values; for rational pieces the denominator must be nonzero on each closed leg, including both endpoint tests at every join. A planar orbit is a geometric image with a least positive period; a limit cycle is isolated by an open set containing no other whole periodic orbit; `Hyperbolic` requires a nonzero divergence integral; `PeriodChart` measures least period on a smooth transverse curve. `Deg` counts polynomial degrees in weights `(1, k)`, and [Fourier.lean](Periodic/Fourier.lean) proves `fourier_description` (equivalence of `Trig d` with finite real Fourier sums through harmonic `d`).

### Section 5 — Prescribed-coefficient Abel equations (Theorem 1.4 & Remark 5.1)

[Nodes.lean](Periodic/Nodes.lean), [Profile.lean](Periodic/Profile.lean), [NodeLimit.lean](Periodic/NodeLimit.lean), [ProfileTail.lean](Periodic/ProfileTail.lean), [Cells.lean](Periodic/Cells.lean), [Partition.lean](Periodic/Partition.lean), [Shot.lean](Periodic/Shot.lean), [ChangeCut.lean](Periodic/ChangeCut.lean), [Transport.lean](Periodic/Transport.lean), [Produce.lean](Periodic/Produce.lean), [WordAssembly.lean](Periodic/WordAssembly.lean), [Growth.lean](Periodic/Growth.lean), and [AbelTheorem.lean](Periodic/AbelTheorem.lean) prove `prescribed_coefficient` given `LuWords`. [OneSign.lean](Periodic/OneSign.lean) and [ZeroSign.lean](Periodic/ZeroSign.lean) directly prove Remark 5.1 (`weak_sign` and `zero_sign`).

### Section 6 — Comparison with rigid systems (Theorem 1.5 & Corollary 1.6)

[Shift.lean](Periodic/Shift.lean), [Perturb.lean](Periodic/Perturb.lean), [RigidPath.lean](Periodic/RigidPath.lean), [Persistence.lean](Periodic/Persistence.lean), and [Rigid.lean](Periodic/Rigid.lean) directly prove `rigid_cycles` (Theorem 1.5). Combining with Theorem 1.4 yields `nested_growth` (Corollary 1.6, given `LuWords`), and combining with `UniformFiniteness` yields `uniform_scalar`.

### Section 7 — Oscillation of the period at a global center (Theorem 1.7)

[Center.lean](Periodic/Center.lean), [Reversal.lean](Periodic/Reversal.lean), [Tilt.lean](Periodic/Tilt.lean), [Polar.lean](Periodic/Polar.lean), [PolarTube.lean](Periodic/PolarTube.lean), [SineAverage.lean](Periodic/SineAverage.lean), [UniformSine.lean](Periodic/UniformSine.lean), [ClockLimit.lean](Periodic/ClockLimit.lean), [PeriodExpansion.lean](Periodic/PeriodExpansion.lean), and [CenterTheorem.lean](Periodic/CenterTheorem.lean) directly prove `critical_periods` (first part of Theorem 1.7) using a fixed angle interval for the period limit, and deduce `critical_growth` (second part of Theorem 1.7) from `LuPolynomial`.

### Appendix A — Closing a finite list of scalar equations around a polygon (Proposition A.1)

[PiecewiseShift.lean](Periodic/PiecewiseShift.lean), [PolygonData.lean](Periodic/PolygonData.lean) (convex polygon from points on a parabola translated to contain the origin), [Rays.lean](Periodic/Rays.lean), [Oval.lean](Periodic/Oval.lean), [Corner.lean](Periodic/Corner.lean), [PolygonTheorem.lean](Periodic/PolygonTheorem.lean), [Polygon.lean](Periodic/Polygon.lean), and [MixedExample.lean](Periodic/MixedExample.lean) directly prove `polygon_comparison` (Proposition A.1) and `mixed_pieces` (worked mixed polynomial/trigonometric example), and deduce `uniform_polygon` from `UniformFiniteness`.

### Shared analysis and cited external results

[Dependency.lean](Periodic/Dependency.lean) applies the analytic flow theorem adapted from PaperLib and Tau Ceti (see [NOTICE](../NOTICE) for the exact files, revisions, and Apache 2.0 terms). [ScalarAnalytic.lean](Periodic/ScalarAnalytic.lean), [FirstDerivative.lean](Periodic/FirstDerivative.lean), [Forcing.lean](Periodic/Forcing.lean), [Transfer.lean](Periodic/Transfer.lean), [Tracking.lean](Periodic/Tracking.lean), [Joint.lean](Periodic/Joint.lean), and [Isolation.lean](Periodic/Isolation.lean) supply the analytic dependence, variational, and isolation lemmas for `Periodic`.

The cited external results supplied explicitly as typed theorem hypotheses are:

1. `SphereGlobalFiniteness` and `SphereTheoremB` (`SurfaceCycles/Defs.lean`): *Global finiteness for analytic families on the sphere* (December 22, 2026 preprint, `agerko1729/o-minimality` revision `5ae44f2cc372`), Corollary 1.1 and Theorem B, together with standard o-minimal finiteness and definable-triviality (disconnectedness) properties (`OMinimalStandardProperties`).
2. `YoccozSmoothConjugacy` (`SurfaceCycles/Defs.lean`): J.-C. Yoccoz (1984), *Conjugaison différentiable des difféomorphismes du cercle dont le nombre de rotation vérifie une condition diophantienne*, Ann. Sci. ÉNS (4) 17, Corollary in the Introduction, p. 335.
3. `LuWords` (`Periodic/Defs.lean`): H. Lu (2026), [Bounds and growth for closed solutions of polynomial Abel equations](https://hexagonmath.org/2612.09712v1), Lemma 3.3 and equations (3.3)–(3.4), pp. 9–10.
4. `LuPolynomial` (`Periodic/Defs.lean`): H. Lu (2026), Theorem 1.3, p. 2, positive branch at `A(t) = t - 1/2` on `[0, 1]`.
5. `UniformFiniteness` (`Periodic/Defs.lean`): OpenAI, *Uniform bounds for planar polynomial limit cycles* (September 24, 2026 preprint), Theorem 1.1, p. 3.
