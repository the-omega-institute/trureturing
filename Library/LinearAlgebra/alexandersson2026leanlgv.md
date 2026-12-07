---
bibkey: alexandersson2026leanlgv
authors: Per Alexandersson
year: 2026
title: "LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers"
doi: null
url: https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1
claim: "The determinant of the complete weighted path matrix equals the signed sum over vertex-disjoint path families."
strata_touched:
  - D5/S3/Combinatorics/WeightedLGV/Signed
license: Apache-2.0
triage: anchor
---

# Signed weighted LGV on finite ranked quivers

## Verified locator

The supplier is Per Alexandersson's LeanLGV at
[commit 8a93de012a16f3429a28a7e54e13d693cfeb74e1](https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1).
The exact adopted theorem is
`LGV.RankedQuiverNetwork.det_pathMatrix_eq_sum_signedVertexDisjoint`,
from `LGV/Quiver/LGV.lean`. This is an attributed source-equivalent adoption of
a known general theorem, with no originality or open-problem-resolution claim.
The complete supplier license is retained at
[LeanLGV-LICENSE.txt](../../docs/reports/lgv-suppliers/LeanLGV-LICENSE.txt).
The supplier tree contains no NOTICE file.

## Scope

The receiver's `Finite`, `Determinant`, `Path`, `Network`, `Split`, `FamilySupport`, `Family`,
`Collision` and `Signed` modules retain the selected live closure of supplier `LGV/Finite.lean`
and `LGV/Quiver/{Path,Network,Split,Family,Collision,LGV}.lean`. The two consumed
pairwise-disjointness definitions from `LGV/Ordered.lean` reside in `Finite`.
Receiving imports and module visibility use the receiver's Lean conventions.
The four terminal product/determinant expansion and cancellation helpers from
`LGV/Finite.lean` reside in `Determinant`. Concrete path and collision modules
consume `Finite`; `Signed` imports both the collision construction and the
determinant algebra. Mathematical declaration names and proof bodies are preserved.
The family component definitions and cast/path/weight/membership identities reside
in `FamilySupport`; `Family` retains the restoration, involution, rank-membership
and signed-weight consequences. The public Lean namespace and declaration names
remain unchanged. The supplier's copyright, author and license notices accompany each source.
Unused reindexing, nonzero, ordered/crossing, unsigned and nonnegative siblings
are excluded. Generic algebra calls the pinned Mathlib APIs directly.

The vertices and each arrow type are finite. A supplied rank into the natural
numbers strictly decreases along every arrow. Source and sink maps are indexed
by `Fin n`, for every `n`, including zero. Edge weights lie in any commutative
ring, including the zero ring. Matrix entries sum all actual `Quiver.Path`
paths, retaining parallel arrows and trivial paths. Families carry their actual
endpoint permutation; its sign acts on the product of path weights.
Vertex-disjointness includes both endpoints. Source and sink maps may repeat,
and edge weights may vanish. The statement assumes no positivity, absence of
zero divisors, endpoint injectivity, crossing criterion or positive family size.
No assertion about all finite DAGs is made without a rank-existence bridge.

The concrete proof enumerates bounded paths, splits paths uniquely at visited
vertices, swaps the two suffixes, restores the dependent family and its
permutation, and selects a collision of maximum rank with least-index tie
breaking. Preservation of that selection makes the swap an involution.
The transposition prevents fixed points and reverses signed weights. Mathlib's
finite involution cancellation, determinant expansion and finite sum APIs then
give the signed LGV identity. Compilation, exact types, axiom closure,
registration and publication are separate receiving obligations.
