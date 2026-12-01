# Cycle systems on finite simple graphs

## Abstract

Graphic circuits are edge sets of closed walks satisfying Mathlib's IsCycle predicate.

**Definition 1.1 (Graphic circuits).**

Lean statement: `D5/S3/Combinatorics/Graph/CycleSystems/GraphicCycleSystem.Circuit`

*Formalization.* `D5/S3/Combinatorics/Graph/CycleSystems/GraphicCycleSystem.Circuit` (`✓ std3`).

*Citation.* Scott Corry, Anton Dochtermann, Solís McClain, David Perkinson and Lixing Yi (2025). *Cycle systems, coparking functions, and h-vectors of matroids*. DOI: [10.48550/arXiv.2509.11460](https://doi.org/10.48550/arXiv.2509.11460). URL: <https://arxiv.org/html/2509.11460v1#S6.Thmthm5.p1.1>.

*Commentary.*

Each edge is an unordered pair of vertices. A circuit is the set of edges of a simple closed cycle in the graph.

**Definition 1.2 (Unique union).**

Lean statement: `D5/S3/Combinatorics/Graph/CycleSystems/GraphicCycleSystem.UniqueUnion`

*Formalization.* `D5/S3/Combinatorics/Graph/CycleSystems/GraphicCycleSystem.UniqueUnion` (`✓ std3`).

*Citation.* Scott Corry, Anton Dochtermann, Solís McClain, David Perkinson and Lixing Yi (2025). *Cycle systems, coparking functions, and h-vectors of matroids*. DOI: [10.48550/arXiv.2509.11460](https://doi.org/10.48550/arXiv.2509.11460). URL: <https://arxiv.org/html/2509.11460v1#S6.Thmthm5.p1.1>.

*Commentary.*

An edge belongs to the unique union of a finite family exactly when it belongs to exactly one member.

**Definition 1.3 (Cycle systems).**

Lean statement: `D5/S3/Combinatorics/Graph/CycleSystems/GraphicCycleSystem.IsCycleSystem`

*Formalization.* `D5/S3/Combinatorics/Graph/CycleSystems/GraphicCycleSystem.IsCycleSystem` (`✓ std3`).

*Citation.* Scott Corry, Anton Dochtermann, Solís McClain, David Perkinson and Lixing Yi (2025). *Cycle systems, coparking functions, and h-vectors of matroids*. DOI: [10.48550/arXiv.2509.11460](https://doi.org/10.48550/arXiv.2509.11460). URL: <https://arxiv.org/html/2509.11460v1#S6.Thmthm5.p1.1>.

*Commentary.*

The family is an unordered finite set of edge sets. Each member is a union of circuits, and the family has size equal to the number of edges plus the number of connected components minus the number of vertices. For every nonempty subfamily its unique union contains a circuit. These are Definitions 3.1 and 3.3 applied to the graphic matroid.

**Definition 1.4 (Number of cycle systems).**

Lean statement: `D5/S3/Combinatorics/Graph/CycleSystems/GraphicCycleSystem.cycleSystemCount`

*Formalization.* `D5/S3/Combinatorics/Graph/CycleSystems/GraphicCycleSystem.cycleSystemCount` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Scott Corry, Anton Dochtermann, Solís McClain, David Perkinson and Lixing Yi (2025). *Cycle systems, coparking functions, and h-vectors of matroids*. DOI: [10.48550/arXiv.2509.11460](https://doi.org/10.48550/arXiv.2509.11460). URL: <https://arxiv.org/html/2509.11460v1#S6.Thmthm5.p1.1>.

*Commentary.*

Count the families on the fixed vertex set. The same family with its members listed in a different order counts once. Distinct edge-set families related by a graph automorphism remain distinct.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CycleSystems/GraphicCycleSystem.Circuit`
- Truth anchor: `D5/S3/Combinatorics/Graph/CycleSystems/GraphicCycleSystem.IsCycleSystem`
- Truth anchor: `D5/S3/Combinatorics/Graph/CycleSystems/GraphicCycleSystem.UniqueUnion`
- Truth anchor: `D5/S3/Combinatorics/Graph/CycleSystems/GraphicCycleSystem.cycleSystemCount`
