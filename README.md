# Only Two Closed Surfaces Cap Limit Cycles in Every Compact Analytic Family: the Sphere and the Projective Plane

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/MXFTB.NDLSF  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25747250  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25747249

## Abstract

We determine the closed connected surfaces on which every compact real analytic family of vector fields has a uniform bound on the number of limit cycles of its members. They are exactly the sphere and the real projective plane. The bound on the sphere is a recent result of others, which we transfer to the projective plane. On every other closed surface we construct one real analytic family, with two parameters on a torus, for which the number of hyperbolic limit cycles of a member is unbounded. On the Klein bottle, for every $n\ge1$ some member without equilibria has exactly $n+1$ periodic orbits, all hyperbolic, and exactly $n-1$ of them separate the surface. On orientable closed surfaces this cannot happen: the limit cycles that separate the surface are uniformly bounded in number in every compact real analytic family, even when they are counted with multiplicity. For smooth one-parameter families on the torus we prove, for each prescribed growth sequence, that every family in a residual subset of a nonempty open set has members with at least the prescribed numbers of attracting and of repelling cycles, at arbitrarily large return periods. We also give superpolynomial lower bounds in the plane and on the cylinder, which extend results of Gerko and Lu. For every sign-changing trigonometric polynomial $g$ and every sufficiently large $d$, depending on $g$, there are trigonometric Abel equations of degree at most $d$, with either one of the two coefficients equal to $g$, that have more than $d^{c\sqrt{\log\log d}}$ hyperbolic periodic solutions, where $c>0$ is an absolute constant. The same growth holds for nested limit cycles of planar polynomial systems with constant angular speed, and for nondegenerate critical orbits of the period function of a polynomial global center.

## Contents

- `paper/limit_cycles_closed_surfaces_v1.pdf`: the paper (v1, 16 pages).
- `paper/limit_cycles_closed_surfaces_v1.tex`: its LaTeX source.
- `lean/`: Lean 4 partial formalization covering twenty statements (start with [`lean/README.md`](lean/README.md) and [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md)).
- `LICENSE` and `NOTICE`: copyright terms and third-party notices.
- `SHA256SUMS`: checksums of the files.

## Lean 4 verification

Lean 4 source: https://github.com/david44hello/paper_limit_cycles_closed_surfaces/tree/main/lean

Verified by Lean 4, `lake comparator`, and `nanoda 0.4.32` across twenty statements using only Lean’s three standard axioms, spanning `SurfaceCycles` (Sections 1–4: two direct, six conditional) and `Periodic` (Sections 5–7 and Appendix A: seven direct, five conditional on cited literature alone). Nine results are proved directly and eleven take explicit theorem hypotheses not proved in this formalization: eight depend solely on cited external literature, while three in `SurfaceCycles` (Theorem 1.1 dichotomy, Theorem 1.2, and Corollary 3.1 on the projective plane) also assume steps of this paper’s own proof (model exhaustion, the Section 3 geometric setup including the definable return-germ family, and the orbit split and multiplicity comparison supplied in the paper by lifting to the sphere).

See [`lean/README.md`](lean/README.md) for the statement table and verification instructions, [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md) for a guide to the proof, and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for the paper-to-Lean map.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 formalization (`lean/`): Copyright (C) Dave Goel 2026–now. All rights reserved for the original Lean formalization and documentation. The modified external sources listed in [`NOTICE`](NOTICE) retain their original terms (see `lean/licenses/`); see [`LICENSE`](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_limit_cycles_closed_surfaces/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_limit_cycles_closed_surfaces/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 09:25:36 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982142** (`2026-12-29 09:42:40 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_limit_cycles_closed_surfaces/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_limit_cycles_closed_surfaces/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (149 files: `lean/` formalization) | RFC 3161 (DigiCert): `2026-12-29 15:41:23 UTC` (verified) | Bitcoin (OpenTimestamps): Pending confirmation (submitted `2026-12-29 15:41 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
