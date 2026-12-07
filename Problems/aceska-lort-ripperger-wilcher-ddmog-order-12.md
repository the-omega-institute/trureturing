---
slug: aceska-lort-ripperger-wilcher-ddmog-order-12
bibkey: aceskalortrippergerwilcher2026minimality
doi: 10.48550/arXiv.2611.10196
url: https://arxiv.org/abs/2611.10196v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest12.connectedArcCounts12_isLeast
---

# Connected minimal sparsity at order 12

## Problem

Question 1.15 of Aceska, Lort, Ripperger and Wilcher asks:

> Given any positive integer $n$, how many arcs must a connected minimal sparsity DDMOG have? Moreover, for which $n$ does this number of arcs differ from $MS(n)$?

Here $n=12$. Determine the minimum in the connected class and compare it with
$MS(12)=18$, the minimum among DDMOGs with no isolated vertices, given by
Definition 1.13, Theorem 1.14 and Table 2. [Question 1.15, p. 5](https://arxiv.org/pdf/2611.10196v1#page=5)

### Statement echo

| Source clause | Lean counterpart |
| --- | --- |
| Oriented simple graph of order 12 | The carrier of `D` is `Fin 12` and the arc relation satisfies `Std.Asymm D.Adj`. Asymmetry excludes loops and opposite arcs. Any 12-element carrier can be relabeled by `Fin 12`. |
| Connected | `D.toSimpleGraphInclusive.Connected` tests connectivity after forgetting arc directions. |
| Difference distance magic labeling | `f : Fin 12 → ℤ` and `IsDDMLabeling D f` require a bijection onto labels $1$ through $12$ and a common incoming-minus-outgoing weight. Weighted cancellation forces this common weight to be zero, so the reused predicate's natural constant covers the integer common weight here. |
| Connected minimum | `IsLeast` gives feasibility at 19 and asserts that every feasible value of `edgeCount D` is at least 19. |
| Comparison with $MS(12)$ | The Lean endpoint gives the connected minimum 19. Combining it with the paper's $MS(12)=18$ gives a gap of one at this order. |

## Motivation

The paragraph immediately preceding Question 1.15 reports that the authors
found no connected example attaining $MS(12)$. A 19-arc construction gives an
upper bound. Excluding 18 arcs determines whether requiring connectedness
raises the minimum. [arXiv:2611.10196v1, p. 5](https://arxiv.org/pdf/2611.10196v1#page=5)

## Gap

The preregistration identifies the order-12 question and the unresolved
completeness step in excluding 18 arcs. The source directly documents the
missing attainment at 18 as a search outcome.
[Preregistration #39805](https://github.com/the-omega-institute/trureturing/issues/39805)

## Route

The weighted vertex sum cancels because each arc contributes its endpoint
product with opposite signs. The sum of the positive labels forces the common
weight to be zero. The general degree-sum theorem and its equality criterion,
applied using the positive degrees of a connected graph, give $36\le 2m$.
If $m<19$, then $m=18$ and the underlying graph is cubic.

At every cubic vertex, a singleton inbound or outbound neighbor label equals
the sum of the two labels on the other side. Relabeling by the consecutive
positive labels gives a self-free row consisting of two ordered labels and
their sum. Symmetry of adjacency is exactly symmetry of row membership. The
reference search includes every such assignment. Forward filtering preserves
the entire ordered enumeration. The five groups of four first rows give
respectively $3,5,5,6,5$ candidates. For each of these 24 unsigned assignments,
the finite check exhibits an adjacency-closed set containing label 1 and
omitting another label. Pulling the set back to the original carrier makes
a walk between these labels impossible.

The 19-arc certificate uses label $i+1$ on index $i$ and verifies orientation,
all balance equations, the arc count and connectivity. The Blueprint records
the arcs, common incoming and outgoing sums and a spanning tree.

## Falsifier

A connected 12-vertex DDMOG with at most 18 arcs would contradict the lower
bound. A repeated or opposite arc, a nonzero witness weight, or a vertex
outside the underlying component of index 0 would invalidate the attainment
certificate.

Dropping connectedness while allowing isolated vertices gives minimum zero.
The edgeless digraph on `Fin 12` is asymmetric. With label `i + 1` at index `i`,
the labels are consecutive and each incoming and outgoing sum is empty.
The common weight is zero, and zero arcs attain the natural lower bound.
The published $MS(12)=18$ retains the no-isolated-vertices condition.

## Evidence

The settling theorem is
`D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest12.connectedArcCounts12_isLeast`.
The proof reuses these order-24 declarations.

- `D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest24.underlying_adj_iff` identifies
  the underlying neighbors in `neighbor_partition`.
- `D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest24.weight_eq_zero` supplies
  balance in `cubic_ddmog_yields_unsigned_rows`.
- `D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest24.three_mul_card_le_two_mul_edgeCount`
  supplies the degree-sum inequality and cubic equality criterion used in
  `eighteen_arcs_yields_unsigned_rows` and `nineteen_le_edgeCount`.
Lean checks search completeness, ordered equality of the two searches, coverage
of the first-row partition, and the closed-set tests for the five groups.
The separate comparison with the no-isolated-vertices minimum uses the paper's
Table 2. [arXiv:2611.10196v1, p. 5](https://arxiv.org/pdf/2611.10196v1#page=5)

## Triage

Question 1.15 at order 12 is settled with connected minimum 19 and a gap of
one relative to the published $MS(12)$. The all-orders classification remains
open within the scope of this dossier.

## ASSUMED-UNVERIFIED

Literature completeness beyond
the checked source and preregistration is `ASSUMED-UNVERIFIED`.
