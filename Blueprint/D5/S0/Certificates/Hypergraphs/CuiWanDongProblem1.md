# A counterexample to Cui–Wan–Dong Problem 1

## Abstract

An expanded theta hypergraph has Berge girth four and its DP and ordinary coloring counts agree for every k ≥ 2.

**Definition 1.1 (The published universal assertion).**

$$\forall V, E : Type, [\operatorname{Finite}\left(V\right)] [\operatorname{Finite}\left(E\right)] [\operatorname{Nonempty}\left(V\right)] \forall H : \operatorname{Hypergraph}\left(V, E\right), \forall g : \mathbb{N}, (\operatorname{HasBergeGirth}\left(\operatorname{edge}\left(H\right), g\right) \land \operatorname{Even}\left(g\right)) \implies \exists N : \mathbb{N}, 0 < N \land (\forall k : \mathbb{N}, k \ge N \implies \operatorname{dpCard}\left(H, k\right) < \operatorname{properCard}\left(H, k\right))$$

*Formalization.* `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.problem1Claim` (`✓ std3`).

*Citation.* Ruiyi Cui, Liangxia Wan, Fengming Dong (2026). *DP color functions versus chromatic polynomials for hypergraphs (I)*. URL: <https://arxiv.org/abs/2602.06747v1>.

*Commentary.*

Problem 1 on p. 2 asks whether every finite simple hypergraph of attained even girth has strictly fewer DP colorings than ordinary proper colorings at every integer k at or above a positive threshold N. The Lean claim quantifies over vertex and edge-index types V and E with instances Finite V, Finite E and Nonempty V, each hypergraph H on those types, and every natural g. The edge map E → Finset V is injective and every edge has at least two vertices. The girth premise requires a Berge cycle of length g and requires g to be at most the length of every Berge cycle. When g is even, the claim asks for a natural N > 0 followed by the strict inequality for every natural k ≥ N. Since N is positive, this quantifies over exactly the integers k ≥ N in the source.

The edge-domain reading of the printed cover definition takes the family of forbidden-map domains to be a subset of the edge set. The edge-deletion rule and the natural cover in §2.2 use these domains. The Berge-cycle convention requires at least two steps. At length one, the printed cyclic incidence condition alone admits a singleton incident vertex and edge. The displayed formal assertion uses the edge-domain and Berge-cycle readings throughout.

## Hypergraphs and the paper's coloring counts

**Definition 1.2 (Simple hypergraph).**

Lean statement: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.Hypergraph`

*Formalization.* `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.Hypergraph` (`✓ std3`).

*Citation.* Ruiyi Cui, Liangxia Wan, Fengming Dong (2026). *DP color functions versus chromatic polynomials for hypergraphs (I)*. URL: <https://arxiv.org/abs/2602.06747v1>.

*Commentary.*

CuiWanDong.Hypergraph V E gives an edge map E → Finset V, a proof of injectivity, and a proof that every support has cardinality at least two. The claim supplies the finite vertex and edge instances and the nonempty vertex instance.

**Definition 1.3 (One-based palette).**

Lean statement: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.PaperColor`

*Formalization.* `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.PaperColor` (`✓ std3`).

*Citation.* Ruiyi Cui, Liangxia Wan, Fengming Dong (2026). *DP color functions versus chromatic polynomials for hypergraphs (I)*. URL: <https://arxiv.org/abs/2602.06747v1>.

*Commentary.*

CuiWanDong.PaperColor k is the subtype of natural labels i with 1 ≤ i ≤ k.

**Definition 1.4 (Forbidden maps on an edge).**

Lean statement: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.EdgeMatching`

*Formalization.* `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.EdgeMatching` (`✓ std3`).

*Citation.* Ruiyi Cui, Liangxia Wan, Fengming Dong (2026). *DP color functions versus chromatic polynomials for hypergraphs (I)*. URL: <https://arxiv.org/abs/2602.06747v1>.

*Commentary.*

CuiWanDong.EdgeMatching S k is a finite set of maps from the vertices of the edge support S to the one-based palette. If two forbidden maps agree at any vertex of S, the maps coincide. This is pairwise disjointness of the graphs on the common domain.

CuiWanDong.Hypergraph.Cover H k assigns an edge matching to each indexed support. CuiWanDong.Hypergraph.Allowed says that the restriction of the coloring to every edge lies outside that edge's forbidden set. CuiWanDong.Hypergraph.Proper says that every edge contains two vertices of different colors.

For H, CuiWanDong.Hypergraph.properCard H k counts proper vertex colorings and CuiWanDong.Hypergraph.coverCard H M counts colorings allowed by the given cover M. CuiWanDong.Hypergraph.dpCard H k is the infimum in the naturals of the range of cover counts. In the finite setting it is the minimum, with the natural cover supplying a cover.

**Definition 1.5 (Natural cover).**

Lean statement: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.naturalCover`

*Formalization.* `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.naturalCover` (`✓ std3`).

*Citation.* Ruiyi Cui, Liangxia Wan, Fengming Dong (2026). *DP color functions versus chromatic polynomials for hypergraphs (I)*. URL: <https://arxiv.org/abs/2602.06747v1>.

*Commentary.*

CuiWanDong.Hypergraph.naturalCover forbids every constant map on each edge, using one forbidden map per palette color on the nonempty support.

## Berge cycles and the indexed witness

**Definition 1.6 (Cyclic successor).**

Lean statement: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.cyclicSucc`

*Formalization.* `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.cyclicSucc` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ruiyi Cui, Liangxia Wan, Fengming Dong (2026). *DP color functions versus chromatic polynomials for hypergraphs (I)*. URL: <https://arxiv.org/abs/2602.06747v1>.

*Commentary.*

DPGirth.cyclicSucc on Fin n advances i to (i+1) modulo n.

**Definition 1.7 (Cyclic incidence data).**

Lean statement: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.CycleData`

*Formalization.* `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.CycleData` (`✓ std3`).

*Citation.* Ruiyi Cui, Liangxia Wan, Fengming Dong (2026). *DP color functions versus chromatic polynomials for hypergraphs (I)*. URL: <https://arxiv.org/abs/2602.06747v1>.

*Commentary.*

DPGirth.CycleData takes an edge map and a natural length n. It gives injective maps for the vertex and edge-index lists from Fin n. The support at each edge index contains the vertex at that position and the vertex at its cyclic successor. Injectivity of the edge map turns distinct indices into distinct edges.

**Definition 1.8 (Berge cycle).**

Lean statement: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.HasBergeCycle`

*Formalization.* `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.HasBergeCycle` (`✓ std3`).

*Citation.* Ruiyi Cui, Liangxia Wan, Fengming Dong (2026). *DP color functions versus chromatic polynomials for hypergraphs (I)*. URL: <https://arxiv.org/abs/2602.06747v1>.

*Commentary.*

DPGirth.HasBergeCycle for an edge map and natural n requires 2 ≤ n and a nonempty type of cyclic incidence data of length n.

**Definition 1.9 (Attained Berge girth).**

Lean statement: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.HasBergeGirth`

*Formalization.* `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.HasBergeGirth` (`✓ std3`).

*Citation.* Ruiyi Cui, Liangxia Wan, Fengming Dong (2026). *DP color functions versus chromatic polynomials for hypergraphs (I)*. URL: <https://arxiv.org/abs/2602.06747v1>.

*Commentary.*

DPGirth.HasBergeGirth for an edge map and natural g requires a Berge cycle of length g and requires g ≤ n for every natural n that is a Berge-cycle length.

DPGirth.Vertex is Fin 10 and DPGirth.Edge is Fin 7. In vertex order s, t, u, v, w, z and leaves ua, ub, va, vb, the map DPGirth.edge assigns the following supports to indices 0 through 6 in order. They are {0,2,6}, {2,1,7}, {0,3,8}, {3,1,9}, {0,4}, {4,5}, and {5,1}.

**Definition 1.10 (Expanded theta hypergraph).**

Lean statement: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.expandedTheta`

*Formalization.* `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.expandedTheta` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ruiyi Cui, Liangxia Wan, Fengming Dong (2026). *DP color functions versus chromatic polynomials for hypergraphs (I)*. URL: <https://arxiv.org/abs/2602.06747v1>.

*Commentary.*

CuiWanDong.expandedTheta uses those ten vertices and seven injectively indexed supports, each of size at least two. The paths are s–u–t, s–v–t and s–w–z–t, with a distinct private leaf added to each edge of the two short paths.

**Definition 1.11 (The four-cycle certificate).**

Lean statement: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.fourCycle`

*Formalization.* `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.fourCycle` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ruiyi Cui, Liangxia Wan, Fengming Dong (2026). *DP color functions versus chromatic polynomials for hypergraphs (I)*. URL: <https://arxiv.org/abs/2602.06747v1>.

*Commentary.*

DPGirth.fourCycle gives vertex indices 0, 2, 1, 3 and edge indices 0, 1, 3, 2, with both injectivity conditions and the two incidences at each step.

**Theorem 1.12 (Girth of the expanded theta).**

$$\operatorname{HasBergeGirth}\left(\operatorname{edge}\left(expandedTheta\right), 4\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.expandedTheta_girth_four` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ruiyi Cui, Liangxia Wan, Fengming Dong (2026). *DP color functions versus chromatic polynomials for hypergraphs (I)*. URL: <https://arxiv.org/abs/2602.06747v1>.

*Commentary.*

The length-four witness goes through s, u, t, v and back to s. The finite incidence checks show that two distinct edges cannot share two vertices and that three distinct edges cannot meet in three distinct cyclic intersection vertices. This excludes lengths two and three, which are all the permitted lengths below four. A private leaf belongs to just one edge and cannot be a cycle vertex.

## Counting with ordered edge coordinates

DPCount.Vertex has the ten named vertices and DPCount.Edge has the seven named edges su, ut, sv, vt, sw, wz and zt. Their Fintype instances enumerate these constructors and their derived equality instances decide equality of constructors.

**Definition 1.13 (Edge arity).**

Lean statement: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.arity`

*Formalization.* `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.arity` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ruiyi Cui, Liangxia Wan, Fengming Dong (2026). *DP color functions versus chromatic polynomials for hypergraphs (I)*. URL: <https://arxiv.org/abs/2602.06747v1>.

*Commentary.*

DPCount.Edge.arity is three on su, ut, sv and vt, and two on sw, wz and zt.

**Definition 1.14 (Vertex at an edge coordinate).**

Lean statement: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.vertex`

*Formalization.* `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.vertex` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ruiyi Cui, Liangxia Wan, Fengming Dong (2026). *DP color functions versus chromatic polynomials for hypergraphs (I)*. URL: <https://arxiv.org/abs/2602.06747v1>.

*Commentary.*

DPCount.Edge.vertex maps each ordered slot to its vertex. Endpoints occur in path order from s toward t, followed on each triple by its private leaf.

DPCount.Edge.vertices is the image of all slots under the slot-to-vertex map. DPCount.Edge.slotEquiv makes this map a bijection from the slots to the subtype of vertices in that support.

**Definition 1.15 (Zero-based palette).**

Lean statement: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.Color`

*Formalization.* `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.Color` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ruiyi Cui, Liangxia Wan, Fengming Dong (2026). *DP color functions versus chromatic polynomials for hypergraphs (I)*. URL: <https://arxiv.org/abs/2602.06747v1>.

*Commentary.*

DPCount.Color k is Fin k. Subtracting one identifies the paper's labels 1 through k with these colors.

**Definition 1.16 (Vertex coloring).**

Lean statement: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.Coloring`

*Formalization.* `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.Coloring` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ruiyi Cui, Liangxia Wan, Fengming Dong (2026). *DP color functions versus chromatic polynomials for hypergraphs (I)*. URL: <https://arxiv.org/abs/2602.06747v1>.

*Commentary.*

DPCount.Coloring k assigns a zero-based color to each named vertex.

**Definition 1.17 (Forbidden tuples on slots).**

Lean statement: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.Matching`

*Formalization.* `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.Matching` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ruiyi Cui, Liangxia Wan, Fengming Dong (2026). *DP color functions versus chromatic polynomials for hypergraphs (I)*. URL: <https://arxiv.org/abs/2602.06747v1>.

*Commentary.*

DPCount.Matching k n is a finite family of color tuples on Fin n. Any two tuples in the family agreeing at a slot coincide.

**Definition 1.18 (Perfect matching of colors).**

Lean statement: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.PerfectMatching`

*Formalization.* `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.PerfectMatching` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ruiyi Cui, Liangxia Wan, Fengming Dong (2026). *DP color functions versus chromatic polynomials for hypergraphs (I)*. URL: <https://arxiv.org/abs/2602.06747v1>.

*Commentary.*

DPCount.PerfectMatching k n assigns a permutation of Fin k to each slot in Fin n. A common color index picks one tuple by evaluating each permutation at that index.

**Definition 1.19 (Forbidden set of a perfect matching).**

Lean statement: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.toMatching`

*Formalization.* `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.toMatching` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ruiyi Cui, Liangxia Wan, Fengming Dong (2026). *DP color functions versus chromatic polynomials for hypergraphs (I)*. URL: <https://arxiv.org/abs/2602.06747v1>.

*Commentary.*

DPCount.PerfectMatching.toMatching takes the image of all common color indices under the tuple map. The permutation at each slot gives the disjointness condition.

**Definition 1.20 (A forbidden perfect-matching tuple).**

Lean statement: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.Fits`

*Formalization.* `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.Fits` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ruiyi Cui, Liangxia Wan, Fengming Dong (2026). *DP color functions versus chromatic polynomials for hypergraphs (I)*. URL: <https://arxiv.org/abs/2602.06747v1>.

*Commentary.*

DPCount.Fits holds if a single common color index generates the given tuple at every slot.

DPCount.Cover k assigns a matching to each named edge on its slots. DPCount.Allowed requires that each edge restriction avoids the corresponding finite set of forbidden tuples. DPCount.Proper requires two vertices of different colors in every distinct edge support.

**Definition 1.21 (Perfect cover).**

Lean statement: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.PerfectCover`

*Formalization.* `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.PerfectCover` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ruiyi Cui, Liangxia Wan, Fengming Dong (2026). *DP color functions versus chromatic polynomials for hypergraphs (I)*. URL: <https://arxiv.org/abs/2602.06747v1>.

*Commentary.*

DPCount.PerfectCover k assigns a perfect matching of the corresponding arity to every named edge.

**Definition 1.22 (Allowed coloring of a perfect cover).**

Lean statement: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.PerfectAllowed`

*Formalization.* `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.PerfectAllowed` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ruiyi Cui, Liangxia Wan, Fengming Dong (2026). *DP color functions versus chromatic polynomials for hypergraphs (I)*. URL: <https://arxiv.org/abs/2602.06747v1>.

*Commentary.*

DPCount.PerfectAllowed requires every edge tuple to fail the Fits condition for its perfect matching.

**Definition 1.23 (Identity perfect cover).**

Lean statement: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.natural`

*Formalization.* `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.natural` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ruiyi Cui, Liangxia Wan, Fengming Dong (2026). *DP color functions versus chromatic polynomials for hypergraphs (I)*. URL: <https://arxiv.org/abs/2602.06747v1>.

*Commentary.*

DPCount.natural uses the identity permutation at every slot of every edge, so the matching forbids exactly the constant tuples on these nonempty edges.

DPCount.coverCard counts the allowed colorings of a given coordinate cover, DPCount.properCard counts proper coordinate colorings, and DPCount.dpCard takes the infimum in the naturals of the range of coordinate cover counts.

**Definition 1.24 (Integer-valued count).**

Lean statement: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.count`

*Formalization.* `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.count` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ruiyi Cui, Liangxia Wan, Fengming Dong (2026). *DP color functions versus chromatic polynomials for hypergraphs (I)*. URL: <https://arxiv.org/abs/2602.06747v1>.

*Commentary.*

DPCount.count casts the Nat.card of the subtype satisfying a predicate to the integers. Its counting uses here have finite carriers.

**Definition 1.25 (Equality indicator).**

Lean statement: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.delta`

*Formalization.* `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.delta` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ruiyi Cui, Liangxia Wan, Fengming Dong (2026). *DP color functions versus chromatic polynomials for hypergraphs (I)*. URL: <https://arxiv.org/abs/2602.06747v1>.

*Commentary.*

DPCount.delta is the integer one when its two colors coincide and zero otherwise.

**Definition 1.26 (Matched color from one slot to another).**

Lean statement: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.transport`

*Formalization.* `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.transport` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ruiyi Cui, Liangxia Wan, Fengming Dong (2026). *DP color functions versus chromatic polynomials for hypergraphs (I)*. URL: <https://arxiv.org/abs/2602.06747v1>.

*Commentary.*

DPCount.transport for a perfect matching first applies the inverse of the source slot's permutation, then the target slot's permutation.

**Definition 1.27 (Short-path interior colors).**

Lean statement: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.ShortInterior`

*Formalization.* `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.ShortInterior` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ruiyi Cui, Liangxia Wan, Fengming Dong (2026). *DP color functions versus chromatic polynomials for hypergraphs (I)*. URL: <https://arxiv.org/abs/2602.06747v1>.

*Commentary.*

DPCount.ShortInterior pairs the color of the internal core vertex with the two private leaf colors in path order.

**Definition 1.28 (Long-path interior colors).**

Lean statement: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.LongInterior`

*Formalization.* `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.LongInterior` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ruiyi Cui, Liangxia Wan, Fengming Dong (2026). *DP color functions versus chromatic polynomials for hypergraphs (I)*. URL: <https://arxiv.org/abs/2602.06747v1>.

*Commentary.*

DPCount.LongInterior is a pair of colors for the two internal vertices in path order.

**Definition 1.29 (Allowed short-path assignment).**

Lean statement: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.ShortOK`

*Formalization.* `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.ShortOK` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ruiyi Cui, Liangxia Wan, Fengming Dong (2026). *DP color functions versus chromatic polynomials for hypergraphs (I)*. URL: <https://arxiv.org/abs/2602.06747v1>.

*Commentary.*

DPCount.ShortOK fixes both endpoint colors and tests the three interior colors. The first triple uses the starting color, middle color and first leaf. The second uses the middle color, terminal color and second leaf. Both tuples must fail Fits.

**Definition 1.30 (Distinguished short-path terminal color).**

Lean statement: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.ShortTarget`

*Formalization.* `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.ShortTarget` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ruiyi Cui, Liangxia Wan, Fengming Dong (2026). *DP color functions versus chromatic polynomials for hypergraphs (I)*. URL: <https://arxiv.org/abs/2602.06747v1>.

*Commentary.*

DPCount.ShortTarget transports the starting color from slot zero to slot one of the first triple, then from slot zero to slot one of the second triple.

**Definition 1.31 (Allowed long-path assignment).**

Lean statement: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.LongOK`

*Formalization.* `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.LongOK` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ruiyi Cui, Liangxia Wan, Fengming Dong (2026). *DP color functions versus chromatic polynomials for hypergraphs (I)*. URL: <https://arxiv.org/abs/2602.06747v1>.

*Commentary.*

DPCount.LongOK fixes both endpoint colors, inserts the two interior colors, and requires all three successive pairs to fail Fits on their respective binary edges.

**Definition 1.32 (Distinguished long-path terminal color).**

Lean statement: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.LongTarget`

*Formalization.* `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.LongTarget` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ruiyi Cui, Liangxia Wan, Fengming Dong (2026). *DP color functions versus chromatic polynomials for hypergraphs (I)*. URL: <https://arxiv.org/abs/2602.06747v1>.

*Commentary.*

DPCount.LongTarget composes the transports from slot zero to slot one of the three binary edges in path order.

**Definition 1.33 (Short-path count term).**

Lean statement: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.shortBase`

*Formalization.* `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.shortBase` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ruiyi Cui, Liangxia Wan, Fengming Dong (2026). *DP color functions versus chromatic polynomials for hypergraphs (I)*. URL: <https://arxiv.org/abs/2602.06747v1>.

*Commentary.*

DPCount.shortBase is the integer k³−2k, before adding the terminal equality indicator.

**Definition 1.34 (Long-path count term).**

Lean statement: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.longBase`

*Formalization.* `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.longBase` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ruiyi Cui, Liangxia Wan, Fengming Dong (2026). *DP color functions versus chromatic polynomials for hypergraphs (I)*. URL: <https://arxiv.org/abs/2602.06747v1>.

*Commentary.*

DPCount.longBase is the integer k²−3k+3, before subtracting the terminal equality indicator.

**Definition 1.35 (Sum over the terminal color).**

Lean statement: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.row`

*Formalization.* `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.row` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ruiyi Cui, Liangxia Wan, Fengming Dong (2026). *DP color functions versus chromatic polynomials for hypergraphs (I)*. URL: <https://arxiv.org/abs/2602.06747v1>.

*Commentary.*

DPCount.row for three distinguished colors u, v and w sums (a+δ(u,y))(a+δ(v,y))(b−δ(w,y)) over all terminal colors y in Fin k.

**Definition 1.36 (Color assignments by path).**

Lean statement: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.Assignments`

*Formalization.* `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.Assignments` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ruiyi Cui, Liangxia Wan, Fengming Dong (2026). *DP color functions versus chromatic polynomials for hypergraphs (I)*. URL: <https://arxiv.org/abs/2602.06747v1>.

*Commentary.*

DPCount.Assignments stores the colors at s and t followed by the first short interior, the second short interior and the long interior.

**Definition 1.37 (Vertex colors from a path assignment).**

Lean statement: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.decode`

*Formalization.* `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.decode` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ruiyi Cui, Liangxia Wan, Fengming Dong (2026). *DP color functions versus chromatic polynomials for hypergraphs (I)*. URL: <https://arxiv.org/abs/2602.06747v1>.

*Commentary.*

DPCount.decode reads each vertex's color from the corresponding coordinate of the path assignment.

**Definition 1.38 (Path assignment bijection).**

Lean statement: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.assignmentEquiv`

*Formalization.* `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.assignmentEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ruiyi Cui, Liangxia Wan, Fengming Dong (2026). *DP color functions versus chromatic polynomials for hypergraphs (I)*. URL: <https://arxiv.org/abs/2602.06747v1>.

*Commentary.*

DPCount.assignmentEquiv uses decode in one direction and reads the vertex colors in path order in the other.

**Definition 1.39 (Pathwise allowance).**

Lean statement: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.AssignmentAllowed`

*Formalization.* `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.AssignmentAllowed` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ruiyi Cui, Liangxia Wan, Fengming Dong (2026). *DP color functions versus chromatic polynomials for hypergraphs (I)*. URL: <https://arxiv.org/abs/2602.06747v1>.

*Commentary.*

DPCount.AssignmentAllowed requires ShortOK for su–ut and sv–vt, and LongOK for sw–wz–zt, with common colors at s and t.

**Theorem 1.40 (The natural cover minimizes the count).**

$$\forall k : \mathbb{N}, k \ge 2 \implies \operatorname{dpCard}\left(expandedTheta, k\right) = \operatorname{properCard}\left(expandedTheta, k\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.expandedTheta_dp_eq_proper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ruiyi Cui, Liangxia Wan, Fengming Dong (2026). *DP color functions versus chromatic polynomials for hypergraphs (I)*. URL: <https://arxiv.org/abs/2602.06747v1>.

*Commentary.*

On each edge, fix an anchor coordinate. The forbidden tuples give bijections between the occupied anchor colors and the occupied colors at each coordinate. Extend these by bijections of the complements to obtain a perfect matching. The extension contains every original forbidden tuple, so the allowed count can only decrease.

For each fixed starting color and actual terminal color y, the two short paths have extension counts a+δ(u,y) and a+δ(v,y), with a=k³−2k. For each triple, summing over its private leaf gives k minus an equality indicator on the core colors. Summing the two triple factors over the internal color gives the short-path count. For the three binary edges, relabel along the path by the matched-color permutations and count the exclusions at the two internal vertices. The long path contributes b−δ(w,y), with b=k²−3k+3. Here u, v and w are the images of the starting color under the respective path permutations, and δ is the equality indicator.

The disjoint interiors give a product. Summing over y gives b(ka²+2a+δ(u,v))−(a+δ(u,w))(a+δ(v,w)). Relative to coincidence of all three targets, the row differences are 0 when all coincide, 2a+1 when the short targets alone coincide, a+1−b when the long target coincides with exactly one short target, and 2a+1−b when all are distinct. For k ≥ 2, a ≥ 0 and b ≤ a+1 make all four differences nonnegative. The identity transports of the natural cover attain coincidence for every starting color.

The vertex and edge bijections identify all seven supports with the supports of the indexed hypergraph. Together with the one-based to zero-based palette equivalence, they give cover and coloring bijections preserving allowance. The natural covers correspond, and their allowed colorings are exactly the proper colorings. The minimum over all covers is attained there.

**Theorem 1.41 (Refutation of Problem 1).**

$$\neg problem1Claim$$

*Proof.* Machine-checked in Lean as `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.problem1_refutation` (`✓ std3`). ∎

*Resolves.* `Problems/cui-wan-dong-2026-problem-1` (refuted) by `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.problem1_refutation`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"cui-wan-dong-2026-problem-1","declaration_gid":"D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.problem1_refutation","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Ruiyi Cui, Liangxia Wan, Fengming Dong (2026). *DP color functions versus chromatic polynomials for hypergraphs (I)*. URL: <https://arxiv.org/abs/2602.06747v1>.

*Commentary.*

Apply the universal assertion to the ten-vertex expanded theta, its seven edges and attained even girth four. For any positive threshold N it gives, choose k=max(N,2). The equality at this k contradicts strict inequality.

The witness has four size-three edges and three size-two edges, placing it outside the uniform case of Theorem 6. The finite incidence certificate concerns this hypergraph. The count comparison holds for every natural k ≥ 2.

## References

- Truth anchor: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.AssignmentAllowed`
- Truth anchor: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.Assignments`
- Truth anchor: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.Color`
- Truth anchor: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.Coloring`
- Truth anchor: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.CycleData`
- Truth anchor: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.EdgeMatching`
- Truth anchor: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.Fits`
- Truth anchor: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.HasBergeCycle`
- Truth anchor: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.HasBergeGirth`
- Truth anchor: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.Hypergraph`
- Truth anchor: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.LongInterior`
- Truth anchor: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.LongOK`
- Truth anchor: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.LongTarget`
- Truth anchor: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.Matching`
- Truth anchor: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.PaperColor`
- Truth anchor: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.PerfectAllowed`
- Truth anchor: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.PerfectCover`
- Truth anchor: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.PerfectMatching`
- Truth anchor: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.ShortInterior`
- Truth anchor: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.ShortOK`
- Truth anchor: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.ShortTarget`
- Truth anchor: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.arity`
- Truth anchor: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.assignmentEquiv`
- Truth anchor: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.count`
- Truth anchor: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.cyclicSucc`
- Truth anchor: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.decode`
- Truth anchor: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.delta`
- Truth anchor: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.expandedTheta`
- Truth anchor: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.expandedTheta_dp_eq_proper`
- Truth anchor: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.expandedTheta_girth_four`
- Truth anchor: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.fourCycle`
- Truth anchor: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.longBase`
- Truth anchor: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.natural`
- Truth anchor: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.naturalCover`
- Truth anchor: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.problem1Claim`
- Truth anchor: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.problem1_refutation`
- Truth anchor: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.row`
- Truth anchor: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.shortBase`
- Truth anchor: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.toMatching`
- Truth anchor: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.transport`
- Truth anchor: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.vertex`
