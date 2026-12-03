# Vertex-rooted kisrhombille coordination

## Abstract

Distances and coordination at a lattice vertex of the triangular-lattice simplex-inclusion graph.

The shared graph has six types of simplex at integer anchors (i,j), namely V, H, B, D, U and W in tag order. Distinct simplices are adjacent when one vertex support includes the other. In particular, a vertex is adjacent to every containing face.

**Definition 1.1 (Lattice vertex at the origin).**

$$root = (0, (0, 0))$$

*Formalization.* `D5/S3/StatisticalMechanics/KisrhombilleVertexCoordination.root` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The root has tag zero and support consisting of (0,0).

**Definition 1.2 (Graph distance).**

$$\forall s: Simplex, (\operatorname{distance}\left(s\right) = \operatorname{SimpleGraph.dist}\left(graph, root, s\right))$$

*Formalization.* `D5/S3/StatisticalMechanics/KisrhombilleVertexCoordination.distance` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Distance is the shortest walk from the specified root.

**Definition 1.3 (Affine score).**

$$\forall t: \operatorname{Fin}\left(6\right), (\forall i: \mathbb{Z}, (\forall j: \mathbb{Z}, (\operatorname{score}\left((t, (i, j))\right) = \operatorname{max}\left(\operatorname{abs}\left(2 \cdot i + \operatorname{alpha}\left(t\right)\right), \operatorname{max}\left(\operatorname{abs}\left(2 \cdot j + \operatorname{beta}\left(t\right)\right), \operatorname{abs}\left(2 \cdot (i + j) + \operatorname{gamma}\left(t\right)\right)\right)\right))))$$

*Formalization.* `D5/S3/StatisticalMechanics/KisrhombilleVertexCoordination.score` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The functions alpha, beta and gamma are the three offset coordinates. In tag order their triples are (0,0,0), (1,0,1), (0,1,1), (1,1,2), (1,1,1) and (1,1,3).

**Theorem 1.4 (Exact distance).**

$$\forall s: Simplex, (\operatorname{distance}\left(s\right) = \operatorname{Int.toNat}\left(\operatorname{score}\left(s\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/KisrhombilleVertexCoordination.distance_formula` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Adjacent simplices have scores differing by at most one. A lattice vertex can descend through an incident edge to a vertex with score two smaller by moving toward zero in one coordinate, or both coordinates when their signs are opposite. Every edge or face of positive score has an incident simplex of score one smaller. These steps give a walk of length equal to the score, and the adjacency bound proves minimality.

**Definition 1.5 (Shell cardinality).**

$$\forall n: \mathbb{N}, (\operatorname{a}\left(n\right) = \operatorname{Set.ncard}\left(\{s: Simplex \mid \operatorname{distance}\left(s\right) = n\}\right))$$

*Formalization.* `D5/S3/StatisticalMechanics/KisrhombilleVertexCoordination.a` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each shell is finite by the bounded coordinate slices.

**Definition 1.6 (Ball cardinality).**

$$\forall n: \mathbb{N}, (\operatorname{b}\left(n\right) = \operatorname{Set.ncard}\left(\{s: Simplex \mid \operatorname{distance}\left(s\right) \le n\}\right))$$

*Formalization.* `D5/S3/StatisticalMechanics/KisrhombilleVertexCoordination.b` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A ball includes every simplex at distance at most its radius.

**Theorem 1.7 (Coordination sequence).**

$$\forall n: \mathbb{N}, (\operatorname{a}\left(n\right) = \operatorname{if} (n = 0) \operatorname{then} (1) \operatorname{else} (\operatorname{if} (n \bmod 2 = 0) \operatorname{then} (6 \cdot n) \operatorname{else} (12 \cdot n)))$$

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/KisrhombilleVertexCoordination.shell_formula` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The score inequalities bound i, j and i+j, so each slice is a rectangle with two corners cut off. The bound for the defining coordinates proves finiteness, and the shared polygon cardinality gives the vertex, horizontal-edge and upward-face counts. Reflection gives the other two edge counts and the downward-face count. The ball sizes at radii 2k and 2k+1 are 18k²+6k+1 and 18k²+30k+13. Subtracting consecutive sizes gives the shell counts stated in OEIS A298036 revision 44, Formula, with partial sums in A298037.

**Theorem 1.8 (Shell and ball generating functions).**

$$((1 - (\operatorname{PowerSeries.X}: \operatorname{PowerSeries}\left(\mathbb{Z}\right))^{2})^{2} \cdot \operatorname{PowerSeries.mk}\left(\lambda n \mapsto (\operatorname{a}\left(n\right): \mathbb{Z})\right) = 1 + 12 \cdot \operatorname{PowerSeries.X} + 10 \cdot \operatorname{PowerSeries.X}^{2} + 12 \cdot \operatorname{PowerSeries.X}^{3} + \operatorname{PowerSeries.X}^{4}) \land ((1 - (\operatorname{PowerSeries.X}: \operatorname{PowerSeries}\left(\mathbb{Z}\right))) \cdot \operatorname{PowerSeries.mk}\left(\lambda n \mapsto (\operatorname{b}\left(n\right): \mathbb{Z})\right) = \operatorname{PowerSeries.mk}\left(\lambda n \mapsto (\operatorname{a}\left(n\right): \mathbb{Z})\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/KisrhombilleVertexCoordination.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Coefficient comparison gives the two identities over the integers. Each denominator factor has constant coefficient one and is a unit in the formal power series ring. The shell numerator is from OEIS A298036, Formula. The ball series divides the shell series by one minus the formal indeterminate, as in OEIS A298037.

## References

- Truth anchor: `D5/S3/StatisticalMechanics/KisrhombilleVertexCoordination.a`
- Truth anchor: `D5/S3/StatisticalMechanics/KisrhombilleVertexCoordination.b`
- Truth anchor: `D5/S3/StatisticalMechanics/KisrhombilleVertexCoordination.distance`
- Truth anchor: `D5/S3/StatisticalMechanics/KisrhombilleVertexCoordination.distance_formula`
- Truth anchor: `D5/S3/StatisticalMechanics/KisrhombilleVertexCoordination.result`
- Truth anchor: `D5/S3/StatisticalMechanics/KisrhombilleVertexCoordination.root`
- Truth anchor: `D5/S3/StatisticalMechanics/KisrhombilleVertexCoordination.score`
- Truth anchor: `D5/S3/StatisticalMechanics/KisrhombilleVertexCoordination.shell_formula`
- Dependency: [D5/S3/StatisticalMechanics/KisrhombilleFaceCoordination](KisrhombilleFaceCoordination.md)
