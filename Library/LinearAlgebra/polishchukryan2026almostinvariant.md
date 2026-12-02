---
bibkey: polishchukryan2026almostinvariant
authors: Alexander Polishchuk, Jack Ryan
year: 2026
title: Almost Invariant Elements in Modular Lattices and Subspaces
doi: 10.48550/arXiv.2612.00906
url: https://arxiv.org/abs/2612.00906v1
claim: Theorem 6.1 gives a quadratic lower bound in characteristic other than two, and page 3 identifies the characteristic-two case as open.
strata_touched:
  - D5/S3/LinearAlgebra/PolishchukRyanCharTwo
license: citation-only
triage: anchor
---

# The one-sided subspace distance

## Verified locator

DOI 10.48550/arXiv.2612.00906. The version record is https://arxiv.org/abs/2612.00906v1.

Page 3, summary item (3), identifies the characteristic-two lower bound as open. Theorem 6.1, on printed page 14, constructs a single orbit in the projective plane for each prime power when the coefficient division ring has characteristic different from two. Its group uses coordinate sign changes to recover coordinate vectors. The directed distance from U to Z is the dimension of U modulo its intersection with Z. [Versioned paper](https://arxiv.org/pdf/2612.00906v1#page=3)

## Companion code

The Lean module adapts Alexander Polishchuk and Jack Ryan's KPLower/Coord.lean, KPLower/Plane.lean and KPLower/Corollaries.lean at revision 70a80bc731c694bd6a13b33add34028082607cfa. The adaptation uses Mathlib restriction and rank-nullity, a quadratic extension in the affine chart, translations and an even Singer sum in characteristic two. The companion code is Apache-2.0. The Apache License 2.0 is included at the repository root. [Pinned companion](https://github.com/jackryan225/almost-invariant-subspaces/tree/70a80bc731c694bd6a13b33add34028082607cfa/KPLower) · [Original licence](https://github.com/jackryan225/almost-invariant-subspaces/blob/70a80bc731c694bd6a13b33add34028082607cfa/LICENSE) · [Apache License 2.0](../../LICENSE)
