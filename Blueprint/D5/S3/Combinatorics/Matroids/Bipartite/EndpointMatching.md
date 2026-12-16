# Endpoint matroids and bipartite matchings

## Abstract

The two endpoint matroids recover the matchings and the minimum vertex cover cost.

**Definition 1.1 (One endpoint matroid).**

Lean statement: `D5/S3/Combinatorics/Matroids/Bipartite/EndpointMatching.endpointMatroid`

*Formalization.* `D5/S3/Combinatorics/Matroids/Bipartite/EndpointMatching.endpointMatroid` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Pull the free matroid back along the endpoint map. An edge set is independent exactly when its endpoint map is injective there.

**Definition 1.2 (Cost of an edge split).**

Lean statement: `D5/S3/Combinatorics/Matroids/Bipartite/EndpointMatching.splitCost`

*Formalization.* `D5/S3/Combinatorics/Matroids/Bipartite/EndpointMatching.splitCost` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Add the natural-number conversions of the two extended ranks. Measure the selected edges in the left endpoint matroid and the remaining edges in the right endpoint matroid.

**Definition 1.3 (Vertex cover).**

Lean statement: `D5/S3/Combinatorics/Matroids/Bipartite/EndpointMatching.Covers`

*Formalization.* `D5/S3/Combinatorics/Matroids/Bipartite/EndpointMatching.Covers` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each edge has its left endpoint in the left vertex set or its right endpoint in the right vertex set.

**Theorem 1.4 (Ranks, matchings and covers).**

Lean statement: `D5/S3/Combinatorics/Matroids/Bipartite/EndpointMatching.reduction`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/Bipartite/EndpointMatching.reduction` (`✓ std3`). ∎

*Citation.* Open Problem Garden (entry posted by mdevos) (2007). *Aharoni-Berger conjecture*. URL: <https://web.archive.org/web/20250119031532id_/http://www.openproblemgarden.org/op/aharoni_berger_conjecture>.

*Commentary.*

Take any edge type E with maps into finite vertex classes L and R. For either side, the rank of every set of edges is the cardinality of its image on that side. A set of edges is independent in both matroids exactly when distinct edges in the set have distinct endpoints on both sides.

For every edge split U and its complement, the image of U on the left and the image of the complement on the right cover every edge. The cover has the same cost as the split. Conversely, given a cover A and B, take U to be the edges whose left endpoint is in A. Then the left image of U lies in A, and the right image of the complement lies in B. The two image inclusions bound the split cost by the size of the cover.

The two comparisons give equal minimum costs in finite bipartite graphs. The reduction uses finite endpoint classes and permits an arbitrary edge type and repeated endpoint pairs. In the simple bipartite graph case, indexing the actual edge set makes the endpoint pair injective. Empty sides and empty parts of a split are included.

## References

- Truth anchor: `D5/S3/Combinatorics/Matroids/Bipartite/EndpointMatching.Covers`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Bipartite/EndpointMatching.endpointMatroid`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Bipartite/EndpointMatching.reduction`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Bipartite/EndpointMatching.splitCost`
