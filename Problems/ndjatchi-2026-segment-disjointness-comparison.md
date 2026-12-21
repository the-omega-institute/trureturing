---
slug: ndjatchi-2026-segment-disjointness-comparison
bibkey: ndjatchi2026mobilevisibility
doi: 10.48550/arXiv.2612.29284
url: https://arxiv.org/abs/2612.29284v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/MutualVisibility/MinimumPair.result
---

# Mobile versus outer and dual visibility of segment disjointness graphs

## Problem

Ndjatchi, Ibarra-Pérez, Séka, Correa-Aguado and Carrera-Escobedo,
arXiv:2612.29284v1, §8(4), ask:

> For small n, Mobµ and µt are incomparable on disjointness graphs. It would be interesting to compare Mobµ with µd and µo as well, and to study the completely mobile version of the problem [15], in which every robot must visit every vertex. In our strategies only one or two robots move, so they give no information on that parameter.

The comparison clause is answered by showing that ordinary mobile
visibility is incomparable with each of outer and dual visibility,
already on five-point segment disjointness graphs.
[Source, p. 19](https://arxiv.org/pdf/2612.29284v1#page=19)

## Motivation

The existing full mutual-visibility reconfiguration result uses shortest
paths in the original connected host. For this question the host is
geometrically constrained and motion is along host edges within one
fixed-cardinality layer. Coverage requires the union of visited
configurations to contain every host vertex.
[Reconfiguration result](../D5/S3/Combinatorics/Graph/MutualVisibility/MinimumPair.lean)

## Gap

| Source clause | Lean counterpart |
| --- | --- |
| Five distinct planar points, no three collinear | Injective maps from `Fin 5` into ℝ × ℝ and noncollinearity of each triple. |
| All closed segments spanned by the points | `GeometricSegment p` is the subtype of actual real closed segments joining distinct points of `p`. |
| Disjointness graph | `geometricSegmentGraph p` has these segments as vertices and uses set disjointness for adjacency. Both realized graphs are connected. |
| Source-graph shortest path | `Sees G S u v` uses a walk of length `G.dist u v` whose occupied support vertices are endpoints. Such a minimum-length walk is a path. |
| Mutual, outer and dual visibility | Both endpoints occupied, at least one occupied, or both in the same occupancy class, respectively. |
| Ordinary mobility | `Mobile` uses a finite sequence of visible sets linked by `Slide`, replacing an occupied vertex by a vacant adjacent vertex, with union equal to the vertex universe. |
| Strict comparison | `result` supplies an outer and dual witness larger than every mobile set on one graph, and a mobile witness larger than every outer or dual set on another. |

The source's completely mobile question requires individually tracked
robot trajectories and is a separate question.

## Route

Use points ordered as
$A=((0,0),(1,1),(2,4),(3,9),(4,16))$ and
$B=((0,0),(0,3),(1,1),(1,2),(3,1))$.
For the finite certificate, label the segments by the lexicographic pairs
$01,02,03,04,12,13,14,23,24,34$, numbered 0 through 9.
Orientation and intersection certificates identify the actual closed-segment
adjacencies. The host distances and shortest-path certificates retain all
internal vertices, so visibility checks refer to geodesics in the source
graph even when longer paths avoiding occupied vertices exist.

In $D(A)$ the set of vertex indices $\{1,2,5,6,8\}$ is both outer
and dual. It is the unique mutual-visibility set of size at least five.
Every legal slide preserves cardinality and changes the configuration.
There is consequently no legal first move from this set, and its five
unoccupied vertices cannot be visited. This excludes every mobile set of
size at least five.

In $D(B)$ start at $\{0,2,3,9\}$ and apply the slides
$0\to7$, $2\to8$, $3\to4$, $7\to6$, $9\to1$, $1\to5$.
The seven configurations are mutual-visibility sets, all slides use actual
host edges, and their union is all ten vertices. Exhausting the 1024
occupancy subsets excludes outer and dual sets of size at least four.
The finite mask certificates first describe the indexed graph. `GeometricSegmentIso`
uses the bijective enumeration to identify that graph with
`geometricSegmentGraph`, and `VisibilityIsoTransfer` carries the visibility
predicates, witness sizes and universal bounds across the isomorphism.

## Falsifier

A mobile set of size at least five on $D(A)$ or an outer or dual set of
size at least four on $D(B)$ would contradict the respective upper
bound. Failure of general position, segment indexing, adjacency,
shortest-path fidelity or any of the positive witness conditions would
invalidate the corresponding comparison.

## Evidence

The formal endpoint
`D5/S3/Combinatorics/Graph/MutualVisibility/SegmentDisjointnessComparison.result`
asserts existence of two injective point maps with no collinear triples and
connected graphs `geometricSegmentGraph A` and `geometricSegmentGraph B`.
Its witness and bound clauses quantify over finite subsets of the
corresponding actual closed-segment subtypes. The witnesses have sizes five
and four, with strict universal bounds on the opposing predicates. The
geometry, walk bridge and finite certificates are in the endpoint's
supporting Lean modules.
Independent enumeration of all 1024 occupied subsets per graph, using
shortest-path distances and connected components of the legal slide graph,
gives the following finite checks. On $D(B)$ the empty set is the only
dual set.

| Point set | Ordinary mobile maximum | Outer maximum | Dual maximum |
| --- | ---: | ---: | ---: |
| A | 4 | 5 | 5 |
| B | 4 | 3 | 0 |

The formal result needs only the opposing strict bounds, hence the exact maxima
in this table are computational corroboration.
[Lean source](../D5/S3/Combinatorics/Graph/MutualVisibility/SegmentDisjointnessComparison.lean) ·
[Source note](../Library/GraphInvariants/ndjatchi2026mobilevisibility.md) ·
[Preregistration #46324](https://github.com/the-omega-institute/trureturing/issues/46324)

## Triage

The formal result gives
$\mathrm{Mob}_\mu(D(A))\le4<5\le\mu_o(D(A)),\mu_d(D(A))$
and
$\mu_o(D(B)),\mu_d(D(B))\le3<4\le\mathrm{Mob}_\mu(D(B))$.
The strict inequalities follow directly from the witness cardinalities and
the universal opposing bounds. This resolves the comparison clause of §8(4).
The completely mobile clause remains open. Coverage by a union of occupied
sets does not establish coverage by each individual robot, so the six-slide
certificate is evidence for ordinary mobility.

## ASSUMED-UNVERIFIED

Publication priority outside the primary source and checked repository
material remains unverified. The source-level resolution claim
are prepared for canonical verification and publication.
