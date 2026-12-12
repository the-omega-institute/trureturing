# Ordered exchange for disconnected triples

## Abstract

Local graph and vertex-order hypotheses give a nonempty enumeration of disconnected triples whose complements satisfy ridge exchange.

**Theorem 1.1 (Complement ridge exchange in the order on disconnected triples).**

$$\forall V \in Type,\; [\operatorname{LinearOrder}\left(V\right)] [\operatorname{Fintype}\left(V\right)], \forall G \in \operatorname{SimpleGraph}\left(V\right),\; \forall first \in V,\; \forall block \in V,\; \forall promoted \in V,\; \forall E \in \operatorname{Finset}\left(V\right),\; \operatorname{LocalFacts}\left(G, first, block, promoted, E\right) \Rightarrow \left(\exists length \in Nat,\; \exists e \in \operatorname{Equiv}\left(\operatorname{Fin}\left(length\right), \operatorname{DisconnectedTriple}\left(G\right)\right),\; 0 < length \land \left(\forall i \in \operatorname{Fin}\left(length\right),\; \forall j \in \operatorname{Fin}\left(length\right),\; i < j \Rightarrow \left(\exists l \in \operatorname{Fin}\left(length\right),\; l < j \land \left(\exists w \in \operatorname{sdiff}\left(\operatorname{C}\left(e, j\right), \operatorname{C}\left(e, i\right)\right),\; \operatorname{sdiff}\left(\operatorname{C}\left(e, j\right), \operatorname{C}\left(e, l\right)\right) = \operatorname{singleton}\left(w\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/LadderCut3Order.exists_ordered_disconnected_triples` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let G be a simple graph on a finite linearly ordered vertex type V. A disconnected triple is a three-element vertex finset whose induced graph is disconnected. On three vertices this is equivalent to inducing at most one edge. Write e for the enumeration and C(e, i) for the complement in V of the underlying triple at index i.

The LocalFacts hypothesis takes vertices first, block, and promoted and a vertex finset E. E consists of exactly the neighbors of first, has cardinality three, is independent, and has block as its least vertex. The vertex promoted belongs to E, differs from block, and is nonadjacent to every neighbor of block that is strictly later than block. Each vertex's neighbors are covered by a finset of cardinality at most three. Every vertex other than first has a strictly earlier neighbor, and every vertex adjacent to all of E equals first.

Put E last and order the other triples in blocks by their least vertex u. Rank the two other vertices by putting nonneighbors of u before neighbors and breaking ties by vertex order. In the block u = block, put promoted ahead of both groups. Compare the two ranks in increasing order lexicographically. The exceptional triple E itself makes the enumeration nonempty.

For earlier S and later T, the proof finds U before T and w in S ∖ T with U ∖ T = {w}. For ordinary triples in different blocks, use the earlier minimum to replace one member of T. Within a block, a shared tail vertex lets S serve as the witness, and disjoint tails use the earlier-ranked tail vertex. When T = E, choose a vertex of S outside E and distinct from first. It misses a member of E by the common-neighbor hypothesis. Taking complements turns the two set differences into the displayed ridge exchange.

LadderCut3Shelling proves LocalFacts for the physical-row graphs in the order along one row and back along the other. It takes first to be a₀, block to be a₁, promoted to be the seam neighbor q of a₀, and E to be {a₁, b₀, q}. The shelling theorem composes e with the bijection from deleted triples to facets and proves the common facet cardinality.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/LadderCut3Order.exists_ordered_disconnected_triples`
