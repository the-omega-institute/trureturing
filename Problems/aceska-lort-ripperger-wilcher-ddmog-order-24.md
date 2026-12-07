---
slug: aceska-lort-ripperger-wilcher-ddmog-order-24
bibkey: aceskalortrippergerwilcher2026minimality
doi: 10.48550/arXiv.2611.10196
url: https://arxiv.org/abs/2611.10196v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest24.connectedArcCounts24_isLeast
---

# Connected minimal sparsity at order 24

## Problem

Question 1.15 of Aceska, Lort, Ripperger and Wilcher asks:

> Given any positive integer $n$, how many arcs must a connected minimal sparsity DDMOG have? Moreover, for which $n$ does this number of arcs differ from $MS(n)$?

The scope of this dossier is $n=24$. Theorem 1.14 and Table 2 give
$MS(24)=36$ for the class with no isolated vertices. Determine the minimum in
the connected class and whether it agrees with $MS(24)$.
[Original question](https://arxiv.org/html/2611.10196v1) · [Preregistration #39745](https://github.com/the-omega-institute/trureturing/issues/39745)

### Statement echo

| Source clause | Lean counterpart |
| --- | --- |
| Oriented simple graph of order 24 | `D : Digraph (Fin 24)` and `Std.Asymm D.Adj`. Asymmetry excludes loops and opposite arcs. Any 24-vertex set can be relabeled by `Fin 24`. |
| Connected | `D.toSimpleGraphInclusive.Connected` tests connectivity after forgetting arc directions. |
| Difference distance magic labeling | `f : Fin 24 → ℤ` and `IsDDMLabeling D f` require a bijection onto the integers $1$ through $24$ and a common incoming-minus-outgoing weight. Weighted cancellation forces the common value to be zero, so the natural constant in the reused predicate also covers the arbitrary integer common weight at this order. |
| Connected minimum | `IsLeast` asserts that 36 is a feasible value of `edgeCount D` and that every feasible value is at least 36. |
| Comparison with $MS(24)$ | The connected minimum 36 combines with the paper's Table 2 value to give equality at 24. |

## Motivation

The conjectured attainment in #39745 asks for a connected certificate reaching
the existing unrestricted bound. It addresses both clauses of Question 1.15
at order 24. The adjoining general theorem supplies the degree-sum lower bound
and its cubic equality criterion for every finite oriented DDM graph with
positive underlying degree at each vertex.

## Gap

The preregistration records its exact-title, related-paper and repository
search. The sources checked there supplied the unrestricted value at order 24
and no connected 36-arc certificate at that order. [Preregistration #39745](https://github.com/the-omega-institute/trureturing/issues/39745)

## Route

For each directed arc $u\to v$, the term $f(u)f(v)$ occurs with opposite signs
in $\sum_v f(v)\operatorname{wt}_f(v)$. The sum is zero. A common weight times
the positive sum of all labels can be zero only when the weight is zero. At a
vertex of positive degree, balance and positive labels give both incoming and
outgoing neighbors. If there are only two neighbors, asymmetry makes them
distinct and balance equates their labels, contrary to injectivity. Thus every
degree is at least three. The arc-to-edge bijection and handshaking give
$3n\le 2m$, with equality exactly when every degree is three. At order 24
connectedness gives the positive-degree hypothesis and the bound $m\ge36$.

The witness uses labels $i+1$ on indices $0$ through $23$. The Lean certificate
checks the 36 distinct arcs, orientation, the label bijection and weight zero at
each vertex. It follows 23 underlying adjacency steps from vertex 0 and covers
all vertices. The two halves of `IsLeast` are attainment by this certificate
and the universal lower bound.

## Falsifier

A connected 24-vertex orientation with consecutive DDM labels and fewer than
36 arcs would contradict the lower bound. A repeated or opposite arc, an
unbalanced vertex, or a vertex outside the underlying component of 0 would
invalidate the supplied attainment certificate.

## Evidence

The settling theorem is
`D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest24.connectedArcCounts24_isLeast`.
Its lower-bound proof consumes
`D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest24.three_mul_card_le_two_mul_edgeCount`.
The Blueprint source records the full oriented arc list, vertex balance sums,
and spanning tree. The order-24 arithmetic comparison uses Definition 1.13,
Theorem 1.14 and Table 2 of the same version. [arXiv:2611.10196v1](https://arxiv.org/html/2611.10196v1)

## Triage

The exact connected minimum at order 24 is proved in Lean. Two proved
consequences follow from the general bound and the attainment certificate.

- The minimum is also 36 among 24-vertex oriented DDM graphs with no isolated
  vertices. `three_mul_card_le_two_mul_edgeCount` gives the lower bound, and the
  connected witness from `connectedArcCounts24_isLeast` still qualifies because
  connectivity on 24 vertices ensures positive degree everywhere.
- A connected 24-vertex DDMOG attains the minimum of 36 arcs exactly when its
  underlying graph is cubic. This is the equality criterion in
  `three_mul_card_le_two_mul_edgeCount` at $3\cdot24=2\cdot36$.

The general classification of connected minima and the orders at which they
differ from $MS(n)$ remain outside this dossier's settlement.

## ASSUMED-UNVERIFIED

Literature completeness
beyond that screen is `ASSUMED-UNVERIFIED`.
