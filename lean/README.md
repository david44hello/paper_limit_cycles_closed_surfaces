<!-- LIVE-LINKS-START -->
**Lean 4 and nanoda verified twenty proofs. Comparator matched all twenty statements.** All twenty proofs use only Lean’s three standard axioms. Nine results are proved directly. Eleven take explicit theorem hypotheses that are not proved in this formalization: eight depend only on cited external literature, while three in `SurfaceCycles` (Theorem 1.1 dichotomy, Theorem 1.2, and Corollary 3.1) also assume steps from the paper’s own argument (model exhaustion, the Section 3 geometric setup including the definable return-germ family, and the orbit split and multiplicity comparison supplied in the paper by lifting to the sphere).

The twelve proofs in `Periodic` (Sections 5–7 and Appendix A) assume no step of the paper’s own argument: seven are proved directly and five take explicit external hypotheses from Lu and OpenAI. The eight proofs in `SurfaceCycles` (Sections 1–4) consist of two direct proofs and six conditional proofs using cited external theorems (the sphere preprint and Yoccoz) and, for three of them, the explicit geometric interfaces named above.

| Check | Scope | Result |
| --- | --- | --- |
| Lean 4 | All twenty proof terms | Passed |
| nanoda | Independent check of the solution proof terms | Passed |
| Comparator | All twenty theorems against the separate formal statements | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_limit_cycles_closed_surfaces/
<!-- LIVE-LINKS-END -->

# Only Two Closed Surfaces Cap Limit Cycles in Every Compact Analytic Family: the Sphere and the Projective Plane

Dave Goel

Theorem numbers as in version 1 of the paper.

Preprint (Zenodo, v1): [doi:10.5281/zenodo.25747250](https://doi.org/10.5281/zenodo.25747250) (all versions: [doi:10.5281/zenodo.25747249](https://doi.org/10.5281/zenodo.25747249)). Permanent record: [mathpreprints.org/MXFTB.NDLSF](https://mathpreprints.org/MXFTB.NDLSF). Lean 4 source: https://github.com/david44hello/paper_limit_cycles_closed_surfaces/tree/main/lean

## Results

### Sections 1–4 (`SurfaceCycles` namespace — 8 statements: 2 direct, 6 conditional)

| Paper claim (v1) | Lean theorem in `SurfaceCycles` | Additional input |
| --- | --- | --- |
| Theorem 1.1 (Section 2.1, projective-plane finiteness) | `theorem_sec2_rp2_uniform_finiteness` | `IsStandardRP2`, `SphereGlobalFiniteness` (cited sphere preprint) |
| Theorem 1.1 (Section 2.2, Klein bottle exact `n + 1` / `n - 1` counts) | `theorem_sec2_klein_bottle_exact_count` | None (direct on standard Klein bottle model `IsStandardKleinBottle`) |
| Theorem 1.1 (Section 2, full closed-surface dichotomy) | `theorem_sec2_uniform_finiteness_dichotomy` | `SphereGlobalFiniteness` (cited) + `ClosedSurfaceClassification` covering the supplied real analytic models (paper-level model-exhaustion input) |
| Theorem 1.2 (Section 3, separating multiplicity bound) | `theorem_sec3_separating_multiplicity_bound` | `S.IsOriented`, `SphereTheoremB` (cited), `OMinimalStandardProperties` (cited), and `AnalyticSurfaceOminSetup` (explicit Section 3 geometric setup, including box/cell decomposition, orbit-chain correspondence, local isolation, and definable return-germ family) |
| Corollary 3.1 (Section 3, one-sided order-one lemma) | `corollary_sec3_one_sided_order_one` | None (direct) |
| Corollary 3.1 (Section 3, total multiplicity bound on `S²` and `ℝP²`) | `corollary_sec3_sphere_rp2_multiplicity_bound` | `IsStandardRP2`, `SphereGlobalFiniteness`, Section 3 inputs on `S²`, Jordan separation on `S²`, and the `ℝP²` orbit-split hypothesis `hOrbitSplit` supplying common projection, orbit image, and multiplicity inequality for two-sided lifts |
| Theorem 1.3 (Section 4, residual torus growth) | `theorem_sec4_torus_generic_growth` | `YoccozSmoothConjugacy` (cited Yoccoz 1984) |
| Section 4 closing observation (no residual uniform bound) | `corollary_sec4_no_residual_uniform_bound` | `YoccozSmoothConjugacy` (cited Yoccoz 1984) |

### Sections 5–7 and Appendix A (`Periodic` namespace — 12 statements: 7 direct, 5 conditional)

| Paper claim (v1) | Lean theorem in `Periodic` | Additional input |
| --- | --- | --- |
| Theorem 1.4 (Section 5, prescribed-coefficient trigonometric Abel lower bound) | `prescribed_coefficient` | `LuWords` (cited Lu, Lemma 3.3) |
| Remark 5.1 (Section 5, sharp weak-sign distinction) | `weak_sign` | None (direct) |
| Remark 5.1 (Section 5, identically zero prescribed coefficient) | `zero_sign` | None (direct) |
| Theorem 1.5 (Section 6, scalar-to-rigid comparison and nested realization) | `rigid_cycles` | None (direct) |
| Section 6 (equivalence with finite real Fourier sums) | `fourier_description` | None (direct) |
| Corollary 1.6 (Section 6, superpolynomial growth of nested rigid cycles) | `nested_growth` | `LuWords` (cited Lu, Lemma 3.3) |
| Section 6 (qualitative uniform scalar finiteness) | `uniform_scalar` | `UniformFiniteness` (cited OpenAI, Theorem 1.1) |
| Theorem 1.7 (Section 7, reversible global center and orbit counts) | `critical_periods` | None (direct) |
| Theorem 1.7 (Section 7, superpolynomial growth of critical orbits) | `critical_growth` | `LuPolynomial` (cited Lu, Theorem 1.3) |
| Proposition A.1 (Appendix A, both polygon comparisons) | `polygon_comparison` | None (direct) |
| Appendix A (qualitative uniform polygon finiteness) | `uniform_polygon` | `UniformFiniteness` (cited OpenAI, Theorem 1.1) |
| Appendix A (worked mixed polynomial and trigonometric example) | `mixed_pieces` | None (direct) |

## Scope Boundaries and Assumed Hypotheses

All external theorems and paper-level geometric interfaces not proved in this formalization are passed as explicit typed `Prop` hypotheses in the theorem signatures rather than declared as axioms:

- **In `Periodic` (Sections 5–7 and Appendix A):** No step of the paper’s own argument is assumed. Only three cited external results appear in [Periodic/Defs.lean](Periodic/Defs.lean): `LuWords` (Lu, Lemma 3.3 and equations (3.3)–(3.4)), `LuPolynomial` (Lu, Theorem 1.3 positive branch at `A(t) = t - 1/2`), and `UniformFiniteness` (OpenAI, September 24, 2026 preprint, Theorem 1.1). All numerical degree comparisons and lower bounds are independent of `UniformFiniteness`. Historical comparisons, the alternative o-minimality remark in Section 1.3, and the proof-level observation of hyperbolicity in Appendix A lie outside the formal statements.
- **In `SurfaceCycles` (Sections 1–4):** The external hypotheses in [SurfaceCycles/Defs.lean](SurfaceCycles/Defs.lean) are `SphereGlobalFiniteness` (Corollary 1.1 of the sphere preprint), `SphereTheoremB` and `OMinimalStandardProperties` (Theorem B of the sphere preprint and standard o-minimal finiteness and definable-triviality (disconnectedness) properties, where `Ran` is the globally subanalytic structure and `M` is its o-minimal expansion), and `YoccozSmoothConjugacy` (Yoccoz 1984, Corollary in the Introduction). In addition, three statements assume explicit interfaces encoding geometric arguments made in Sections 2–3 of the paper:
  1. `theorem_sec2_uniform_finiteness_dichotomy` assumes `ClosedSurfaceClassification` stating that the supplied real analytic models (`S²`, `ℝP²`, `T²`, `K`, branched covers `Σ_g` for `g ≥ 2`, and real blow-ups `N_h` for `h ≥ 3`) exhaust all closed connected real analytic surfaces up to real analytic diffeomorphism.
  2. `theorem_sec3_separating_multiplicity_bound` assumes `AnalyticSurfaceOminSetup`, which supplies consistent crossing sides, the Grauert embedding and coordinate-box `C¹` cell decomposition with both directions of the periodic-orbit / cyclic-chain correspondence, local flow-box isolation, and an `M`-definable family of analytic first-return germs covering all separating limit cycles (definability of the composed return-germ family is passed as an input rather than derived inside Lean; Lean proves single transverse crossing, bounded piece count, definable cyclic chains via `SphereTheoremB`, definable lex-min representatives, uniform count, finite vanishing order, the logarithmic-derivative order limit, 1D o-minimal finiteness, and the total multiplicity sum bound).
  3. `corollary_sec3_sphere_rp2_multiplicity_bound` assumes Jordan separation on `S²`, the Section 3 inputs on `S²`, and `hOrbitSplit` on `ℝP²`, which takes a common projection `π`, orbit image equality `π '' O_tilde = O`, and the multiplicity comparison `orbitMultiplicity (F_RP2.eval p) O ≤ orbitMultiplicity (F_S2.eval p) O_tilde` for two-sided orbits as explicit inputs (supplied in the paper by a degree-one lift); Lean splits each finite selection into one-sided and two-sided orbits, proves order one for one-sided orbits, proves injectivity of selected lifts, and bounds the combined sum.

The [reading guide](WHAT_TO_READ.md) traces every result to its Lean modules and details each external citation and scope boundary.

## Verification

Use Lean and Mathlib 4.37.1. The toolchain and package revisions are pinned, and each library keeps its own elaboration settings in [lakefile.toml](lakefile.toml) (`SurfaceCycles` sets `pp.unicode.fun = true`, `autoImplicit = false`, and `relaxedAutoImplicit = false`; `Periodic` uses the default Lean 4.37.1 settings). From this directory (`lean/`) run:

```sh
bash scripts/check.sh
lake env lean PrintAxioms.lean
lake --no-cache comparator
```

The script verifies the recorded statement hashes in [FROZEN_STATEMENTS_SHA256SUMS](FROZEN_STATEMENTS_SHA256SUMS), scans all source files, builds `SurfaceCycles`, `Periodic`, and `RegistrySolution`, and checks [AUDIT.md](AUDIT.md) against [CLAIM_MAP.tsv](CLAIM_MAP.tsv); Comparator is run separately by `lake --no-cache comparator`. The proofs declare no additional axioms.

**Separation of challenge placeholders from proved theorems:** [RegistryChallenge.lean](RegistryChallenge.lean) is a standalone statement file containing twenty open proof slots strictly for Comparator input; those placeholder slots are separate from the twenty proved declarations exported by [RegistrySolution.lean](RegistrySolution.lean) (via [SurfaceCycles.lean](SurfaceCycles.lean) and [Periodic.lean](Periodic.lean)). Comparator verifies that the completed proof terms in `RegistrySolution` match the twenty formal statements in `RegistryChallenge`. The comparison of the Lean statements with the paper is a separate review.

## Credits and terms

Copyright (C) Dave Goel 2026–now. All rights reserved. The [license](../LICENSE) covers the original Lean formalization and documentation.

The analytic-dependence proofs inside `Periodic` use modified third-party excerpts of [PaperLib](https://github.com/google-deepmind/formal-papers/tree/da9b15ab8c9721efc19d9b9763e6ece65ddc7db7) and [Tau Ceti](https://github.com/TauCetiProject/TauCeti/tree/8da081f38942c3b2b4930ac863f772106d6ef9d8). See [NOTICE](../NOTICE) for the exact files, revisions, and changes. Those modified third-party excerpts retain their Apache 2.0 terms in [licenses/](licenses/).
