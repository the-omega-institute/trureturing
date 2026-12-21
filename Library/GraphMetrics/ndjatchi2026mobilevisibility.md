---
bibkey: ndjatchi2026mobilevisibility
authors: Christophe Ndjatchi, Teodoro Ibarra-Pérez, Hippolyte Séka, Hans Christian Correa-Aguado, V. H. Carrera-Escobedo
year: 2026
title: Mobile mutual-visibility of disjointness graphs of segments differs from the static visibility variants
doi: 10.48550/arXiv.2612.29284
url: https://arxiv.org/abs/2612.29284v1
claim: "Section 8(4) asks how ordinary mobile mutual visibility compares with dual and outer visibility in segment disjointness graphs, and separately asks about completely mobile visibility."
strata_touched:
  - D5/S3/Combinatorics/Graph/MutualVisibility/SegmentDisjointnessComparison
  - D5/S3/Combinatorics/Graph/MutualVisibility/CompleteMobileFivePoint
license: CC-BY-4.0
triage: anchor
---

# Mobile and static visibility of segment disjointness graphs

## Verified locator

The version used is arXiv v1, DOI [10.48550/arXiv.2612.29284](https://doi.org/10.48550/arXiv.2612.29284). [arXiv v1 record](https://arxiv.org/abs/2612.29284v1)

The verified scope is arXiv v1 pp. 1–2 and 19. Pages 1–2 give the definitions. On p. 19, §8(4) asks how ordinary mobile mutual visibility compares with dual and outer visibility in segment disjointness graphs and separately asks about completely mobile visibility, in which every robot must visit every vertex. [Definitions, pp. 1–2](https://arxiv.org/pdf/2612.29284v1#page=1) · [§8(4) comparison and completely-mobile clause, p. 19](https://arxiv.org/pdf/2612.29284v1#page=19)

The source is arXiv:2612.29284v1, p. 19, §8(4).

> For small n, Mobµ and µt are incomparable on disjointness graphs. It would be interesting to compare Mobµ with µd and µo as well, and to study the completely mobile version of the problem [15], in which every robot must visit every vertex. In our strategies only one or two robots move, so they give no information on that parameter.

The source defines the graph $D(P)$ whose vertices are the actual closed
segments joining distinct points of a planar point set $P$ in general
position. Two segments are adjacent precisely when their intersection is
empty, including at their endpoints. For the finite certificate, each
unordered endpoint pair supplies an index for one such segment.

For a set $S$ of occupied vertices, visibility of two distinct endpoints
requires some shortest path in $D(P)$ with all internal vertices outside
$S$. Mutual visibility requires this for both endpoints occupied, outer
visibility for at least one occupied, dual visibility for both endpoints
occupied or both vacant, and total visibility for every pair. The mobile
predicate requires a sequence of mutual-visibility configurations with
single-token slides along graph edges, covering every vertex collectively.

The source credits Dettlaff, Lemańska, Rodríguez-Velázquez and Yero
(reference [5], DOI 10.26493/1855-3974.3410.9bc) for the mobile notion,
and Cicerone et al. (reference [3]) for the static variants. Its Remark 1.6
already establishes incomparability with total visibility, and Corollary 1.5
bounds the differences for sufficiently large point sets.

The five-point comparison in
`D5/S3/Combinatorics/Graph/MutualVisibility/SegmentDisjointnessComparison.result`
addresses both strict directions for each of outer and dual visibility.
The theorem uses `geometricSegmentGraph` on the subtype of actual real
closed segments. The bijective enumeration by endpoint pairs connects the
finite certificate to these graphs by graph isomorphism.
It uses the ordered point sets
$A=((0,0),(1,1),(2,4),(3,9),(4,16))$ and
$B=((0,0),(0,3),(1,1),(1,2),(3,1))$. On $D(A)$ a simultaneous outer
and dual witness of size five exceeds every mobile set. On $D(B)$ a
mobile witness of size four exceeds every outer or dual set.
The complete-mobile question requires each individual robot to visit
every vertex and remains open in this result.

[Primary version, pp. 1–2, 4, 19](https://arxiv.org/pdf/2612.29284v1) ·
[Version and author metadata](https://arxiv.org/abs/2612.29284v1) ·
[Preregistration #46324](https://github.com/the-omega-institute/trureturing/issues/46324)

Publication priority outside the primary source and the checked repository
material remains unverified.

## Completely mobile visibility on five-point graphs

For the completely mobile clause of §8(4), five distinct real planar points
with no three collinear give a graph whose vertices are the actual closed
segments. A configuration assigns fixed robot labels injectively to those
segments. Each move slides one robot to a vacant adjacent vertex and fixes
all other labels. At each state, every pair of robots has a shortest path
in the original graph that avoids all other robots. In a single finite
covering trace, each label visits every vertex.

`D5/S3/Combinatorics/Graph/MutualVisibility/CompleteMobileFivePoint.result`
gives a four-label covering trace on every such graph and bounds every
natural label count admitting such a trace by four. It also gives an
ordinary mobile starting set of size four and bounds every ordinary mobile
starting set by four. Orientation signs identify the actual segment graph
with one of three representatives. Isomorphisms transfer a checked
four-label trace and the ordinary upper bound. For positive label counts,
the sequence of occupied sets gives ordinary mobility and injectivity
preserves the launch size. The zero-label bound is immediate.
[Verified locator](#verified-locator) ·
[Lean source](../../D5/S3/Combinatorics/Graph/MutualVisibility/CompleteMobileFivePoint.lean) ·
[Preregistration #46337](https://github.com/the-omega-institute/trureturing/issues/46337)
