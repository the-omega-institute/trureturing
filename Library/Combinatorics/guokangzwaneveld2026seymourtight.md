---
bibkey: guokangzwaneveld2026seymourtight
authors: Krystal Guo; Ross J. Kang; Gabrielle Zwaneveld
year: 2026
title: "Seymour-tight orientations"
doi: null
url: https://arxiv.org/abs/2603.29626v1
claim: "Lemma 2.2 characterizes Seymour-tight tournaments as regular tournaments. Its regular-to-tight direction proves that every exact second out-neighborhood in a regular tournament is its first in-neighborhood. Section 8 states Conjecture 8.2 about converse invariance under equal first in-, first out-, and exact second outdegrees."
strata_touched:
  - D5/S3/Combinatorics/Graph/SeymourSharpness/OddReverseCapacity
license: citation-only
triage: anchor
---

# Regular tournaments and reverse exact neighborhoods

## Verified locator

https://arxiv.org/abs/2603.29626v1

## Mathematical scope

Lemma 2.2 supplies the regular tournament fact used inside the predecessor set.
An exact second neighbor is different from the root, is not a first neighbor,
and is reached by two actual directed edges. In a regular tournament these
vertices are exactly the first in-neighbors.

The odd reverse capacity obstruction combines this tournament fact with equality
in an internal arc bound and ambient neighborhood closure. That obstruction is
a separate synthesis; the paper is not asserted to state it. The obstruction
does not resolve Conjecture 8.2 or its degree-four case.

The consumed Lean supplier is Tyler B. Hughes's
`regular_tournament_secondOutNbr_eq_inNbr` in
`SeymourSNC/StrongSeymourAndZeroSlack.lean`, together with
`two_mul_sum_outDeg_in_subset_le` in `SeymourSNC/Basic.lean`, at
[revision 67ecfee75947bed15c546b46633d8f12f3a05b07](https://github.com/mathdiscoveries/seymour-second-neighborhood/tree/67ecfee75947bed15c546b46633d8f12f3a05b07).
The relation/filter adaptations retain the same finite arc count and the same
induced exact-second predicate. Copyright, full Apache-2.0 license and the
condition for replacing the ports by the repository's own pinned Mathlib are
in `docs/reports/licenses/seymour-second-neighborhood/`.
