---
slug: aceska-lort-ripperger-wilcher-ddmog-order-11
bibkey: aceskalortrippergerwilcher2026minimality
doi: 10.48550/arXiv.2611.10196
url: https://arxiv.org/abs/2611.10196v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest11.connectedArcCounts11_isLeast
---

# Connected minimal sparsity at order 11

## Problem

Question 1.15 of Aceska, Lort, Ripperger and Wilcher asks the following.

> Given any positive integer $n$, how many arcs must a connected minimal sparsity DDMOG have? Moreover, for which $n$ does this number of arcs differ from $MS(n)$?

At $n=11$, determine the connected minimum and compare it with $MS(11)=17$.
Definition 1.13 takes $MS(n)$ over difference distance magic oriented graphs
(DDMOGs) with no isolated vertices. Theorem 1.14 and Table 2 supply the value
at order 11. [Question 1.15 and Table 2, p. 5](https://arxiv.org/pdf/2611.10196v1#page=5)

### Statement echo

| Source clause | Lean counterpart |
| --- | --- |
| Simple oriented graph of order 11 | `D : Digraph (Fin 11)` and `Std.Asymm D.Adj`. Asymmetry excludes loops and opposite arcs. Any eleven-element vertex set can be relabeled by `Fin 11`. |
| Connected | `D.toSimpleGraphInclusive.Connected` requires connectivity after forgetting arc directions. |
| Difference distance magic labeling, Definitions 1.1–1.2 | `f : Fin 11 → ℤ` and `IsDDMLabeling D f` require a bijection onto the integers 1 through 11 and a common incoming-minus-outgoing weight. The common weight is zero by weighted cancellation, so Lean's natural constant covers the source's integer common weight here. |
| Connected minimum | `IsLeast` gives attainment at 18 and a lower bound of 18 for every feasible `edgeCount D`. |
| Comparison with $MS(11)$ | The connected minimum 18 exceeds the paper's no-isolated-vertices minimum 17 by one. |

## Motivation

The paragraph preceding Question 1.15 reports that the authors found no
connected example attaining $MS(11)$. A connected 18-arc witness and exclusion
of 17 arcs show that the connectedness requirement raises the minimum.
[arXiv:2611.10196v1, p. 5](https://arxiv.org/pdf/2611.10196v1#page=5)

## Gap

The paper's account leaves the exact connected minimum at order 11 open.
The lower bound needs a complete exclusion of connected 17-arc assignments,
and the upper bound needs a connected certificate with 18 arcs.
[Preregistration #39847](https://github.com/the-omega-institute/trureturing/issues/39847)

## Route

Multiply each vertex weight by its label and sum over the vertices. Each arc
contributes the product of its endpoint labels once with each sign, so the
sum vanishes. The positive sum of the labels forces the common weight to zero.
At a positive-degree vertex, balance requires both incoming and outgoing
neighbors. Degree two would equate the labels of two distinct neighbors.
Connectedness therefore gives degree at least three everywhere. The
arc-to-edge bijection and handshaking give $33\le 2m$. If $m<18$, then $m=17$
and the degree sum is 34. Exactly one vertex has degree four and the other ten
have degree three.

Relabel by the consecutive labels $1,\ldots,11$. The entry $a_{vu}$ is
$+1$ for $u\to v$, $-1$ for $v\to u$, and zero for no arc. The diagonal is
zero, $a_{vu}=-a_{uv}$, and $\sum_{u=1}^{11}u a_{vu}=0$ for each $v$. Row
support sizes are four at the exceptional label and three elsewhere. A nonzero
entry is equivalent to underlying adjacency. Lean proves that every full
assignment satisfying these conditions occurs in the finite enumeration. In
order of the degree-four label from 1 through 11, the returned counts are
$0,28,0,20,0,20,0,20,0,16,0$, for 104 assignments in total.

For each assignment the certificate checks a set containing label 1, omitting
some label, and closed under all nonzero entries from its members. Its inverse
image under the label bijection is closed under underlying adjacency. By
induction along a walk, every vertex reachable from label 1 belongs to this
set. Connectedness would give a walk to an omitted label, a contradiction.

### Attainment certificate

Index the vertices by `Fin 11` with label $i+1$ at index $i$. In label
coordinates the ordered pairs below give the tails and heads.

```text
(1,2), (1,3), (2,10), (2,11), (3,10), (4,2), (4,6), (5,1), (5,9),
(6,11), (7,2), (7,6), (8,4), (8,7), (9,2), (9,3), (10,5), (11,8)
```

The pairs are distinct with no loops or opposites. In label order, both the
incoming and outgoing sums equal $5,21,10,8,10,11,8,11,5,5,8$. Starting at
label 1, each of these underlying edges links a reached vertex to a new one.

```text
(1,2), (1,3), (1,5), (2,4), (2,7), (2,9), (2,10), (2,11), (4,6), (4,8)
```

These ten edges form a spanning tree. The witness gives attainment, and the
lower bound gives leastness.

## Falsifier

A connected orientation on eleven vertices with consecutive DDM labels and
at most 17 arcs would contradict the lower bound. A duplicate, loop or
opposite arc, unequal incoming and outgoing sums, or a missing adjacency
in the spanning tree would invalidate the stated attainment certificate.

## Evidence

The declaration handle is
`D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest11.connectedArcCounts11_isLeast`.
The proof transports digraphs to signed rows and proves enumeration
completeness. It proves list equality between the bit-mask search and the
original row search. The kernel checks the per-label counts, the proper
closed-set witnesses and the connected 18-arc witness.
The order-24 development supplies the degree-sum bound
`three_mul_card_le_two_mul_edgeCount`, the pointwise bound `three_le_degree`,
the count equality `edgeCount_eq_card_edgeFinset`, and the lemmas
`underlying_adj_iff` and `weight_eq_zero`. The comparison uses the published
no-isolated-vertices minimum. [Theorem 1.14
and Table 2, p. 5](https://arxiv.org/pdf/2611.10196v1#page=5)

## Triage

At order 11, the connected minimum is 18 and the gap relative to $MS(11)$
is one. The all-orders comparison in Question 1.15 remains outside this
dossier's settlement.

## ASSUMED-UNVERIFIED

The literature screen recorded on 4 December 2026 found no earlier exact
order-11 connected minimum in the checked preprints, citation indexes,
and author data. Priority beyond that screen remains `ASSUMED-UNVERIFIED`.
[Source and literature scope](https://arxiv.org/pdf/2611.10196v1#page=5)
