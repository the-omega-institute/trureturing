---
bibkey: formalpapers2026haxell
authors: Formal Papers Team
year: 2026
title: Lopsided independent transversals in formal-papers
doi: null
url: https://github.com/google-deepmind/formal-papers/blob/658b2fbcb57f796710fef90180ea45e5f169d282/PaperLib/Combinatorics/SimpleGraph/VertexStability/King.lean
claim: Degree-sum bounds give an independent exact transversal of disjoint nonempty parts.
strata_touched:
  - D5/S3/Combinatorics/Graph/Transversals/Haxell
license: Apache-2.0
triage: anchor
---

# Lopsided independent transversals

## Verified locator

The exact-transversal theorem is stated at lines 582–591 and proved through line 612 of the pinned Lean source. [Pinned Lean source](https://github.com/google-deepmind/formal-papers/blob/658b2fbcb57f796710fef90180ea45e5f169d282/PaperLib/Combinatorics/SimpleGraph/VertexStability/King.lean)

## Scope

The Lean supplier is google-deepmind/formal-papers, revision
`658b2fbcb57f796710fef90180ea45e5f169d282`,
`PaperLib/Combinatorics/SimpleGraph/VertexStability/King.lean`.
Its exact-transversal declaration occupies lines 582-612; its statement is lines
582-591. The live supporting Haxell section occupies lines 55-614. The source
credits the lopsided Haxell independent-transversal theorem to Haxell (1995, 2001).
This entry cites that formal source and makes no claim to a new literature theorem.

For a finite simple graph H and a finite indexed family of pairwise disjoint
nonempty parts P(i), assume every vertex in P(i) has degree at most d(i), with
d(i) at most D. Only when d(i) is positive require |P(i)| at least D+d(i).
The conclusion is an independent finite set contained in the union of the parts
and intersecting each part in exactly one vertex. Empty types and zero local
degrees are within the statement's scope.

The retained proof uses cluster growth, feasible augmentation and a decreasing
finite positional weight. The intersection-only form is private and supplies
the exact-transversal endpoint. Hajnal's lemma and King's later clique results
are outside this port.

The full [Apache-2.0 license](../../docs/reports/haxell-supplier/LICENSE.txt)
applies. The modified-file notice is in the Lean source. The source file carries
no separate copyright header. The root and each ancestor directory through
`PaperLib/Combinatorics/SimpleGraph/VertexStability` contain no NOTICE or copyright
file at this revision. The upstream source SHA-256 is
`8aa354cf3d35ecdec5da80266c65eead57e7f3fca0920e4b60e5d348634231b9`;
the license SHA-256 is
`cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30`.

Replace this port with direct calls when this repository's own pinned Mathlib
contains an equivalent full-scope theorem with accepted standard axiom closure.
