# Mobile versus outer and dual segment visibility

## Abstract

Ordinary mobile mutual visibility is incomparable with both outer and dual visibility on five-point segment disjointness graphs.

**Theorem 1.1 (Two strict comparisons).**

Lean statement: `D5/S3/Combinatorics/Graph/MutualVisibility/SegmentDisjointnessComparison.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MutualVisibility/SegmentDisjointnessComparison.result` (`✓ std3`). ∎

*Resolves.* `Problems/ndjatchi-2026-segment-disjointness-comparison` (proved) by `D5/S3/Combinatorics/Graph/MutualVisibility/SegmentDisjointnessComparison.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"ndjatchi-2026-segment-disjointness-comparison","declaration_gid":"D5/S3/Combinatorics/Graph/MutualVisibility/SegmentDisjointnessComparison.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Christophe Ndjatchi, Teodoro Ibarra-Pérez, Hippolyte Séka, Hans Christian Correa-Aguado, V. H. Carrera-Escobedo (2026). *Mobile mutual-visibility of disjointness graphs of segments differs from the static visibility variants*. DOI: [10.48550/arXiv.2612.29284](https://doi.org/10.48550/arXiv.2612.29284). URL: <https://arxiv.org/abs/2612.29284v1>.

*Commentary.*

Section 8(4) of the source asks how mobile visibility compares with the dual and outer variants. The theorem uses geometricSegmentGraph on the subtype of actual real closed segments joining distinct points. Two vertices are adjacent exactly when their segments are disjoint. Both point configurations are in general position and both graphs are connected.

Visibility of a pair requires an original-host shortest path whose internal vertices lie outside the occupied set. Mutual visibility requires both endpoints occupied, outer visibility requires at least one occupied, and dual visibility requires endpoints in the same occupancy class. A mobile set additionally admits a sequence of single-token slides along host edges through mutual-visibility states whose union covers the host.

Take A = ((0,0),(1,1),(2,4),(3,9),(4,16)) and B = ((0,0),(0,3),(1,1),(1,2),(3,1)). For the finite certificates, index the ten segments lexicographically by their endpoint pairs. This bijection gives the graph isomorphism that transfers the certificate comparisons to the actual closed-segment graphs. On A the unique mutual-visibility set of size at least five is both outer and dual, and it has no legal slide to a distinct visible set. Every mobile set has size at most four, while this static witness has size five.

On B the four occupied segments numbered 0, 2, 3 and 9 admit slides from 0 to 7, 2 to 8, 3 to 4, 7 to 6, 9 to 1 and 1 to 5. Each state satisfies mutual visibility and all ten vertices occur in their union. The finite certificates exclude every outer and every dual set of cardinality at least four. The opposing strict cardinality bounds prove incomparability with both static variants.

The resolution concerns the comparison clause of Section 8(4). The completely mobile version also raised there requires every individual robot to visit every vertex and remains open here.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/MutualVisibility/SegmentDisjointnessComparison.result`
