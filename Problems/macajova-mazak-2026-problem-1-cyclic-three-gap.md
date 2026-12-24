---
slug: macajova-mazak-2026-problem-1-cyclic-three-gap
bibkey: macajovamazak2026covering
doi: 10.7151/dmgt.2622
url: https://arxiv.org/abs/2509.05501v2
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/ComponentPacking/FactorCriticalMatching
---

# The rational gap in Máčajová–Mazák Problem 1 at cyclic connectivity three

## Problem

> Let r ∈ (0,1) ∩ ℚ be a fraction and k ≥ 2 an integer. Does there exist a cyclically k-connected cubic graph G such that m₃(G)=r?

Problem 1 appears in §1, p. 1 of arXiv:2509.05501v2 and on journal p. 599.
Here m₃(G) is the maximum over triples of perfect matchings of the
fraction of all graph edges in their union. A cyclic cut has a cycle
in each of the two induced sides.
[Versioned preprint](https://arxiv.org/pdf/2509.05501v2#page=1) ·
[Journal DOI](https://doi.org/10.7151/dmgt.2622)

## Motivation

Perfect matching balance on bipartite graphs relates the cardinalities
of the matched color classes. The odd-block argument uses a corresponding
balance between blocks and untouched vertices.
[Matching balance](../Blueprint/D5/S3/Combinatorics/Graph/ComponentPacking/FactorCriticalMatching.md)

The Petersen graph realizes 4/5. Agarský's thesis §4.1 Theorem 4 reports
the interval (23/27,1) using the circular ladder and the vertex-deleted
Petersen graph. Its full-replacement discussion addresses 23/27.
Karabáš et al. Theorems 6.8 and 6.10 supply the quasi-bipartite
crossing argument and a closely related single-block construction.
[Thesis](https://dcs.fmph.uniba.sk/bakalarky/obhajene/Detail.php?id=406) ·
[Quasi-bipartite precedent](https://arxiv.org/pdf/2505.17569v1#page=17)

## Gap

The preregistered claim is that every rational r with 4/5 < r < 23/27
and every natural N admit a finite simple cubic graph of order greater
than N, of cyclic edge connectivity exactly three and with m₃(G)=r.
This strengthens the cyclic connectivity lower bound for k=3 and
adds arbitrary order. The remaining connectivities, the other ratios,
and the universal lower bound conjecture have separate scopes.
[Registration](https://github.com/the-omega-institute/trureturing/issues/45924)

## Route

Take an even prism with t ≥ 4 vertices in each part and replace a
vertices of one part by copies of Petersen minus one vertex, with
1 ≤ a ≤ t. Each perfect matching crosses each odd block an odd
number of times. The untouched t vertices use exactly t matching
edges to the blocks. Hence every block has exactly one matching
crossing. Charge the edges to their unique block. Every selected block
restores a Petersen matching by adding the deleted root. Its three
matchings cover at most twelve of the fifteen charged edges. The three
prism matching classes lift simultaneously and attain twelve in each
selected block and three in each intact block.

The edge count is 3t + 12a, the maximum union count is 3t + 9a,
and the order is 2t + 8a. For r=p/q choose an even s ≥ 4 with s>N and
t=s(4p−3q), a=s(q−p). Then 1≤a≤t, t is even, and the ratio is
(t+3a)/(t+4a)=p/q. The order equals 2sq>N.

The prism has every nontrivial cut of size at least three and remains
connected after deletion of any vertex. A split Petersen fiber has at
least two crossing internal edges by restoring the root on the side
of at least two ports. A cut of size at most two therefore splits at
most one fiber. With no split fiber the base cut gives a contradiction.
With exactly one split, the external edges are uncut and the rest of
the base is connected, forcing all three ports to the same side.
Restoring the root there contradicts the Petersen cut bound. A selected
block has boundary three and contains an inner pentagon. Its complement
has minimum degree at least two and therefore contains a cycle.

## Falsifier

A counterexample to the construction would require an admissible ratio
and order bound for which the chosen graph fails cubicity, the maximum
coverage equality, or one of the two cyclic-cut clauses. Checking a
single triple of matchings cannot establish the maximum.

## Evidence

[Registration](https://github.com/the-omega-institute/trureturing/issues/45924) gives the exact quantifiers and the construction.
The native graph, matching transfer, ratio and both cut bounds are
expressed in the accompanying Lean owners.
[Lean endpoint](../D5/S3/Combinatorics/Graph/CubicGraphs/MacajovaMazakProblemOne.lean) ·
[Blueprint](../Blueprint/D5/S3/Combinatorics/Graph/CubicGraphs/MacajovaMazakProblemOne.md)

## Triage

Tier 1, a bounded subcase of the numbered published question. The
admission basis is the registered external problem subcase and the
parameterized matching and cut constructions in the live proof path.
The preregistration credits the proposed one-part restriction to GPT Pro
and the literature/finite-graph checks to a Codex CLI seat.
[Registration](https://github.com/the-omega-institute/trureturing/issues/45924) ·
[Literature note](../Library/GraphMatchings/macajovamazak2026covering.md)

## ASSUMED-UNVERIFIED

Publication priority beyond the bounded preregistration search remains
unverified, including the complete forward-citation set and the
unpublished manuscript cited by Agarský.
