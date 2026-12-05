---
slug: aceska-lort-ripperger-wilcher-ddmog-order-25
bibkey: aceskalortrippergerwilcher2026minimality
doi: 10.48550/arXiv.2611.10196
url: https://arxiv.org/abs/2611.10196v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest25.connectedArcCounts25_isLeast
---

# Connected minimal sparsity at order 25

## Problem

Question 1.15 of Aceska, Lort, Ripperger and Wilcher asks:

> Given any positive integer $n$, how many arcs must a connected minimal sparsity DDMOG have? Moreover, for which $n$ does this number of arcs differ from $MS(n)$?

At $n=25$, determine the connected minimum and compare it with $MS(25)=38$,
the minimum for DDMOGs with no isolated vertices given by Definition 1.13,
Theorem 1.14 and Table 2.
[Question 1.15](https://arxiv.org/html/2611.10196v1#S1.Thmtheorem15) · [Issue #39965](https://github.com/the-omega-institute/trureturing/issues/39965)

### Statement echo

| Source clause | Lean counterpart |
| --- | --- |
| Oriented simple graph of order 25 | `D : Digraph (Fin 25)` and `Std.Asymm D.Adj` specify the vertex count and exclude loops and opposite arcs. A bijection with `Fin 25` relabels any 25-element vertex set. |
| Connected | `D.toSimpleGraphInclusive.Connected` requires connectivity after forgetting the directions. |
| Difference distance magic labeling | `f : Fin 25 → ℤ` and `IsDDMLabeling D f` specify a bijection onto the integer labels $1$ through $25$ and a common natural-valued incoming-minus-outgoing weight. Weighted cancellation with positive labels forces every common integer weight to be zero, so the predicate also covers an integer common weight at order 25. |
| Connected minimum | `IsLeast` asserts that 38 is feasible and that every feasible `edgeCount D` is at least 38. |
| Comparison with $MS(25)$ | The Lean endpoint gives 38. Combining it with the paper's $MS(25)$ gives equality at order 25. |

## Motivation

A connected 38-arc orientation would attain the degree-sum lower bound after
rounding to a whole number of arcs. It would also attain the published
minimum for the class with no isolated vertices.

## Gap

The pinned preprint reports connected examples attaining $MS(n)$ for orders
13 through 23. The authors' order-25 companion example has three underlying
components, of orders 6, 6 and 13. The literature and repository screen
recorded for this question found no prior exact connected result at order 25.
[Preprint](https://arxiv.org/html/2611.10196v1) · [Pinned companion example](https://github.com/zachwilcher/DDMOG/blob/e087045a726b8e760dac7307a3e762d79c3ddc34/graphs/sparsest_ddmogs/order_25_ddmog_not_connected.txt) · [Issue #39965](https://github.com/the-omega-institute/trureturing/issues/39965)

## Route

Connectivity on 25 vertices gives positive underlying degree everywhere.
The frozen degree-sum inequality gives $75 \le 2m$ for an orientation with
$m$ arcs, hence $38 \le m$. For attainment, assign label $i+1$ to index $i$
and use the 38 directed pairs in the Blueprint. The Lean proof checks
asymmetry, the label bijection, zero weight at each vertex and the arc count.
It follows the 24 underlying edges of the supplied spanning tree from
index $0$ to reach every vertex. These facts give both parts of `IsLeast`.

## Falsifier

A connected order-25 DDMOG with at most 37 arcs would contradict the lower
bound. A repeated arc, a loop, an opposite pair, a nonzero weight or a vertex
omitted by the spanning tree would invalidate the attainment certificate.

## Evidence

The settling theorem is
`D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest25.connectedArcCounts25_isLeast`.
Its lower bound uses
`D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest24.three_mul_card_le_two_mul_edgeCount`.
The Blueprint records the arc list, common label sums and spanning tree.
The supplied orientation was found by a local SAT search. The proof checks
its certificate directly in Lean. The paper supplies the value $MS(25)=38$
used for the comparison. [Theorem 1.14 and Table 2](https://arxiv.org/html/2611.10196v1#S1.Thmtheorem14)

## Triage

The exact connected minimum at order 25 is 38 and equals $MS(25)$. This
settles both clauses of Question 1.15 at order 25.

## ASSUMED-UNVERIFIED

Literature completeness beyond the checked sources is `ASSUMED-UNVERIFIED`.
