---
slug: dabrowski-et-al-2024-open-problem-2
bibkey: dabrowski2024priceofindependence
doi: 10.1016/j.ejc.2023.103821
url: https://arxiv.org/abs/1910.05254v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Incidence/LineGraphReconstruction
---

# Dabrowski et al., Open Problem 2

## Problem

> Open Problem 2. Does there exist a \(K_{1,3}\)-free near-bipartite graph
> \(G\) with \(\operatorname{ifvs}(G)>\operatorname{fvs}(G)\)?

Here \(K_{1,3}\)-free means no induced claw. An independent feedback
vertex set partitions the vertices into an independent set and an
induced forest. The two minima count deleted vertices.
[Corrected proof, §5, p. 21](https://ndownloader.figshare.com/files/70061724#page=21) ·
[arXiv v1, §5, p. 23](https://arxiv.org/pdf/1910.05254v1#page=23)

## Motivation

Theorem 4 characterizes when all \(H\)-free near-bipartite graphs have
equal ordinary and independent feedback minima, with \(H=K_{1,3}\)
excluded from its statement. Line graphs supply a natural search class
because an independent set of line-graph vertices corresponds to a
matching in the root graph.
[Definitions and Theorem 4](https://ndownloader.figshare.com/files/70061724#page=3) ·
[Line-graph incidence](../D5/S3/Combinatorics/Graph/Incidence/LineGraphReconstruction.lean)

## Gap

The witness must exclude induced claws, admit an independent feedback
set, and force every independent feedback set to exceed the ordinary
minimum on the same graph.

## Route

Add the edges \((1,10),(2,7),(3,9),(6,10)\) to the path on
\(0,\ldots,10\) and take its line graph. Label the ten path edges
\(0,\ldots,9\) in order and the four added edges \(10,\ldots,13\) in
the displayed order. The neighbors of a line-graph vertex meet one of
the two endpoints of its root edge. Three pairwise nonadjacent
neighbors would need three distinct endpoints.

The deletion \(\{10,11,12,13\}\) leaves the line graph of the original
path. The deletion \(\{0,2,4,6,9\}\) is independent and leaves vertices
in path order \(3,12,8,7,11,1,10,13,5\). The two complements therefore
embed into paths and are acyclic.

Any feedback set must hit every cycle. The proof checks seven triangles
and six additional cycles as closed Mathlib walks. Its search processes
the supports in order and branches over vertices of the first unhit
support. A feasible deletion always contains a branch vertex, and the
remaining budget decreases by one when such a vertex is chosen. The
seven triangles suffice to exclude ordinary deletions of size at most
three. The combined supports, with independence checked at successful
leaves, exclude independent deletions of size at most four.

## Falsifier

An induced claw, an ordinary feedback set of size at most three, an
independent feedback set of size at most four, or a failure of either
displayed deletion to meet its stated conditions would invalidate the
corresponding clause of this construction.

## Evidence

The Lean theorem proves the existential over graphs on \(\mathrm{Fin}\,14\),
with an independent feedback set and least cardinalities \(m<n\).
The proof instantiates it with \(m=4\) and \(n=5\). Its transitive
axioms are `propext`, `Classical.choice` and `Quot.sound`.
[Lean source](../D5/S3/Combinatorics/Graph/VertexDeletion/DabrowskiIndependentFeedback.lean) ·
[Source note](../Library/GraphMatchings/dabrowski2024priceofindependence.md) ·
[Issue #45632](https://github.com/the-omega-institute/trureturing/issues/45632)

## Triage

Tier 1. The published existence question has an affirmative answer.

### What the settlement shows

The four added edges give a feedback set. Independence rules out
all deletions of that size that could leave a forest, and the
five-vertex independent deletion attains the next possible size.
Thus the strict gap is sharp on this graph and the minimum positive
integer gap is attained. The theorem is
`D5/S3/Combinatorics/Graph/VertexDeletion/DabrowskiIndependentFeedback.openProblem2`.

The example establishes that the claw-free near-bipartite class fails
ifvs-identity, resolving the excluded case of Theorem 4. A bound on
the price of independence throughout that class lies outside the
existential conclusion.
[Theorem 4](https://ndownloader.figshare.com/files/70061724#page=3)

## ASSUMED-UNVERIFIED

The bounded literature screen found no prior resolution in the inspected
forward citations or topical sources. It covered the six Semantic Scholar
records citing the arXiv preprint and related work on decycling, line graphs,
subset transversals, and near-bipartite graphs. The journal wording was
checked in the DOI-bearing corrected proof. Priority beyond that search
and the final issue typesetting remain unverified.
[Source probe issue](https://github.com/the-omega-institute/trureturing/issues/45632) ·
[Related line-graph construction](https://arxiv.org/abs/1707.09402)
