---
slug: estrada-moreno-2025-multiset-antidimension-refutation
bibkey: estradamorenoetal2025multisetanonymity
doi: 10.48550/arXiv.2507.08433
url: https://arxiv.org/html/2507.08433v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Distances/K338MetricDimension.metric_dimension_eq_sixteen
---

# Estrada-Moreno et al.'s multiset antidimension question

## Problem

The second question in §6 of arXiv:2507.08433v1 asks the following.

> Is it true that $\kappa(G)\geq 2$ for any connected graph $G$?

Section 3.1 poses the bound for graphs with at least three vertices and
gives $\kappa(K_2)=1$. The claim follows that scope. [Question](https://arxiv.org/html/2507.08433v1#S6.I1.i2) · [Scope](https://arxiv.org/html/2507.08433v1#S3.SS1.p3.1)

| Source clause | Lean counterpart |
| --- | --- |
| Every finite simple connected graph of order at least three | Every $n\geq 3$ and every `SimpleGraph (Fin n)` satisfying `G.Connected`. Labeling the vertices loses no finite graph. |
| Eligible set $S$ | A nonempty `Finset (Fin n)` unequal to `Finset.univ`. |
| The multiset representation of $v$ | The elements of $S$ mapped through the native shortest-path distance `G.dist v`, preserving multiplicities. |
| The equivalence class of $v$ | The vertices of $V(G)\setminus S$ having that same multiset, including $v$. |
| $\kappa(G)\geq2$ | Some eligible $S$ has every outside class of size at least two. For a fixed $S$ the exact $k$ is the smallest class size, and $\kappa(G)$ is the maximum of those minima. |

Definition 2 gives the distance multiset and §2.2 gives the minimum
over classes in the complement. For a nonempty $S$, vertices in $S$
have a zero in their multiset and outside vertices have none. The
whole vertex set would leave no classes. The empty set would assign
the same empty multiset to every vertex, giving class size $n$.
Proposition 5 gives the upper bound $n-1$, consistent with the
nonempty proper sets used in the question.
[Definition 2](https://arxiv.org/html/2507.08433v1#Thmtheorem2) · [Outside classes](https://arxiv.org/html/2507.08433v1#S2.SS2.p2.1) · [Proposition 5](https://arxiv.org/html/2507.08433v1#Thmtheorem5)

## Motivation

Exact finite graph distances support both the metric dimension of
the product $K_3\times K_3\times K_8$ and the class-size question here.
The present question groups outside vertices by unordered distance
multisets and asks how large their smallest class can be.

## Gap

The source gives the bound for trees of order at least three and
reports finding no graph with $\kappa(G)=1$ in its implementations.
The connected-graph question allows cycles and requires a statement
over all graph orders. The counterexample below contains triangles.

## Route

Use vertices 0 through 9. Join 0 to 1 through 5, add the path
$1$–$2$–$3$–$4$–$5$, and add edges $3$–$6$, $4$–$7$, $5$–$8$,
and $8$–$9$. A descent by one along a neighboring edge gives a
walk of the tabulated length to each target. Every oriented edge
can decrease a target column by at most one, so induction bounds
the length of every walk from below by its table entry. This
certifies the shortest-path table and connectedness.

For each of the $2^{10}-2=1022$ nonempty proper subsets $S$, enumerate
the distance multiplicities from outside vertices to $S$. An outside
vertex with a differing count from each other outside vertex has
a singleton class. Every eligible subset has such a vertex.

## Falsifier

A subset whose outside vertices all share their multiset with some
other outside vertex would defeat the witness. A mismatch between a
table entry and an actual shortest-path distance would invalidate
the distance certificate.

## Evidence

The source for `claim` and `result : ¬ claim` uses a kernel
decision for the subset enumeration. Each finite set is represented
by the sublist of its members in the fixed vertex list. A difference
in one multiplicity suffices to distinguish two distance multisets.
The scoped probe established the same negation with axiom dependencies
`propext`, `Classical.choice`, and `Quot.sound`.
[Preregistration #44208](https://github.com/the-omega-institute/trureturing/issues/44208) ·
[Library note](../Library/GraphMetrics/estradamorenoetal2025multisetanonymity.md)

## Triage

Tier 1 external question. The admission basis is
`open-problem-resolution`. The proof shape is `content`, using a
graph-specific walk certificate and `bounded-enumeration` to refute
the universal claim.

The witness has $\kappa(G)=1$ because every eligible set has minimum
class size one. This also excludes an exact $2$-MARS in the witness.
The source's tree bound applies to trees of order at least three.
The classification of graphs with $\kappa(G)=1$ and the separate
cycle question remain outside this argument.

## ASSUMED-UNVERIFIED

The preregistration records repository and public issue and PR searches
by arXiv identifier with no duplicate found. Broader literature
completeness, priority, and agreement with later versions are unverified.
