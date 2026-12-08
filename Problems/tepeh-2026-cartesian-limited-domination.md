---
slug: tepeh-2026-cartesian-limited-domination
bibkey: tepeh2026cartesianlimiteddomination
doi: null
url: https://arxiv.org/abs/2606.22428v2
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/CartesianProduct/TepehLimitedDominationRefutation.result
---

# A family of counterexamples to Tepeh’s Problem 14 on 1-limited domination

## Problem

For all finite simple connected graphs \(G,H\), does
\[
\gamma_1^L(G\square H)
=\min\{\gamma_1^L(G)|V(H)|,\gamma_1^L(H)|V(G)|\}
\]
hold? In each graph, \(\gamma_1^L\) is the least size of a vertex set \(D\)
such that every vertex outside \(D\) has a neighbor in \(D\) and every
vertex in \(D\) has at most one neighbor outside \(D\). In the Cartesian
product, an edge changes one coordinate along an edge of its factor and
leaves the other coordinate fixed. [Problem 14, p. 14](https://arxiv.org/pdf/2606.22428v2#page=14) ·
[Definitions, p. 3](https://arxiv.org/pdf/2606.22428v2#page=3)

## Motivation

Theorem 7 proves the right-hand side is always an upper bound. All exact
values for \(k=1\) obtained in the paper attain that bound. Problem 14
asks whether connected factors force equality at \(k=1\).
[Theorem 7, pp. 9–10](https://arxiv.org/pdf/2606.22428v2#page=9) ·
[Problem 14, p. 14](https://arxiv.org/pdf/2606.22428v2#page=14)

## Gap

Attainment on those families leaves open whether the product minimum can
fall strictly below both order-scaled factor minima. Two copies of the
same connected graph suffice, and the additive deficit grows without
bound as the clique order increases.
[Issue #41884](https://github.com/the-omega-institute/trureturing/issues/41884)

## Route

For each integer \(c\ge11\), join a clique \(C=K_c\) to the ten-vertex
path \(p_1,\ldots,p_{10}\) by the single edge \(rp_1\) with \(r\in C\).
The resulting graph \(G_c\) is connected and has order \(c+10\).

Every feasible factor set retains a clique vertex, since otherwise a
vertex of \(C\setminus\{r\}\) would be undominated. A retained clique
vertex sees every omitted clique vertex, so at most one clique vertex
can be omitted. Each omitted path vertex other than \(p_1\) needs a
retained path neighbor. Choosing one such neighbor per omitted vertex
gives an injection because a retained vertex can have at most one
omitted neighbor. If \(t\) path vertices are omitted, then
\(t\le(10-t)+1\), so \(t\le5\). Every feasible set therefore has at
least \(c+4\) vertices.

The complement of \(\{r,p_1,p_4,p_5,p_8,p_9\}\) attains that bound.
The omitted clique vertex \(r\) has a retained clique neighbor. The
retained clique vertices see only \(r\) among the omissions. The
retained path vertices \(p_2,p_3,p_6,p_7,p_{10}\) have respective sole
omitted neighbors \(p_1,p_4,p_5,p_8,p_9\), covering all five path
omissions. Both endpoints of the bridge are omitted. Thus
\(\gamma_1^L(G_c)=c+4\).

In \(G_c\square G_c\) put \(F=\{p_3,p_6,p_7,p_{10}\}\) and let
\(T=\{p_1,\ldots,p_{10}\}\setminus F\). Take \(D_c\) to be the
complement of the disjoint rectangles \(F\times V(G_c)\) and
\(C\times F\). Every vertex in \(F\) has a path neighbor in \(T\).
An omission in the first rectangle reaches \(D_c\) by moving its first
coordinate to \(T\). An omission in the second reaches \(D_c\) by moving
its second coordinate to \(T\).

For a retained pair with first coordinate in \(C\), the second
coordinate is outside \(F\). The clique has no edge into \(F\), so only
second-coordinate moves into \(F\) reach omissions. Each vertex outside
\(F\) has at most one neighbor in \(F\). For a retained pair with first
coordinate in \(T\), second-coordinate moves stay in \(D_c\). The
possible omitted first coordinates lie in \(F\) when the second
coordinate is outside \(F\), and in \(C\cup F\) otherwise. Each vertex
of \(T\) has at most one neighbor in \(C\cup F\). In particular, \(p_1\)
has the bridge neighbor \(r\) and no neighbor in \(F\).

The rectangles remove \(4(c+10)+4c\) vertices, so the feasible set has
size
\[
|D_c|=(c+10)^2-4(c+10)-4c=c^2+12c+60.
\]
For the two identical factors, the proposed minimum of the two
order-scaled factor values is \((c+4)(c+10)\). Hence
\[
\gamma_1^L(G_c\square G_c)
\le c^2+12c+60
=(c+4)(c+10)-2(c-10)
<(c+4)(c+10)
\]
for every \(c\ge11\). The actual deficit is at least \(2(c-10)\).
At \(c=11\), the witness size is \(313\) and the proposed value is
\(315\). This one instance refutes the universal equality in Problem 14.
The family shows that the gap from Theorem 7's upper bound is unbounded
even for identical connected factors.
[Problem 14, p. 14](https://arxiv.org/pdf/2606.22428v2#page=14)

## Falsifier

For any \(c\ge11\), a feasible factor set with fewer than \(c+4\) vertices
would contradict the counting bound. A failure of either feasibility
condition for the displayed factor set would invalidate its upper bound.
An undominated omitted product vertex or a retained product vertex with
two omitted neighbors would invalidate the rectangle witness and its
product upper bound.

## Evidence

Section 2 of the paper uses finite simple graphs. Lean quantifies over
independent finite vertex types with `Fintype`, arbitrary `SimpleGraph`
values on those carriers and `Connected` hypotheses on both factors.
The formulation uses `SimpleGraph.boxProd` for the Cartesian product.
The `IsOneLimitedDominating` predicate combines `SimpleGraph.IsDominating`
with the bound on the number of outside neighbors of each selected
vertex. The \(\gamma_1^L\) minimum is encoded as the infimum of feasible
natural-number cardinalities and is attained because the full vertex
set is feasible.

The Lean source uses \(c=u+11\) for \(u:\mathbb N\) and the carrier
`Fin (u + 11) ⊕ Fin 10`. The bridge joins the two zero labels.
The path labels are zero-based, so the factor omits clique label \(0\)
and path labels \(\{0,3,4,7,8\}\), while \(F\) uses path labels
\(\{2,5,6,9\}\). The private declarations `gamma_factor`,
`productD_feasible`, `productD_card` and `product_deficit` give the
factor minimum, rectangle feasibility, witness size and uniform deficit
bound. The public theorem `result` is stated as `¬ claim` and uses
`product_deficit 0` with the same connected factor twice.
[Lean source](../D5/S3/Combinatorics/Graph/CartesianProduct/TepehLimitedDominationRefutation.lean) ·
[Literature note](../Library/AdjacencyProduct/tepeh2026cartesianlimiteddomination.md)

## Triage

Tier 1 published question. The typed resolution is Refuted.
[Issue #41884](https://github.com/the-omega-institute/trureturing/issues/41884)

## ASSUMED-UNVERIFIED

The exact value of \(\gamma_1^L(G_c\square G_c)\) remains undetermined
here. The witness gives an upper bound on the minimum and a lower
bound on the deficit. Literature priority remains unverified.
