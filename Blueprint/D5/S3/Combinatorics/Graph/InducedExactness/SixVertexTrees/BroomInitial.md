# Small connected exact broom hosts

## Abstract

Connected exact broom hosts of order seven contain an independent triple, and order-eight hosts admit a finite representative cover.

**Theorem 1.1 (Cover at order eight).**

Lean statement: `D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees/BroomInitial.cover8`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees/BroomInitial.cover8` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every connected graph on eight vertices satisfying RestrictedExact for the broom is isomorphic to a graph from the list of 83 masks. The list comes from the checked nonempty attachment blocks and is used in the order-nine cover.

**Theorem 1.2 (An independent triple at order seven).**

Lean statement: `D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees/BroomInitial.independent7`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees/BroomInitial.independent7` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every connected graph on seven vertices satisfying RestrictedExact for the broom has three distinct pairwise nonadjacent vertices. The representative isomorphism transfers the triple from one of the 55 checked order-seven masks. The order-sixteen obstruction uses the triple in the broom component argument.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees/BroomInitial.cover8`
- Truth anchor: `D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees/BroomInitial.independent7`
- Dependency: [D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees/Replay](Replay.md)
