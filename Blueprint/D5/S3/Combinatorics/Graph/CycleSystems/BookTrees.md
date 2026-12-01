# Exact enumeration of book cycle systems

## Abstract

Book cycle systems correspond bijectively to labelled trees on the spine-to-spine paths.

**Theorem 1.1 (Exact book count).**

Lean statement: `D5/S3/Combinatorics/Graph/CycleSystems/BookTrees.book_count_exact`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CycleSystems/BookTrees.book_count_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Scott Corry, Anton Dochtermann, Solís McClain, David Perkinson and Lixing Yi (2025). *Cycle systems, coparking functions, and h-vectors of matroids*. DOI: [10.48550/arXiv.2509.11460](https://doi.org/10.48550/arXiv.2509.11460). URL: <https://arxiv.org/html/2509.11460v1#S6.Thmthm5.p1.1>.

*Commentary.*

For every n at least three the number of cycle systems on bookOn n is (n − 1)^(n − 3). This proves the enumeration clause of Conjecture 6.5.

Each member is a pair of path labels and becomes an edge. In a nonempty subfamily the exclusive path labels are exactly the degree-one vertices. A cycle subfamily has none, while a nonempty forest has at least two. There are n − 2 edges on n − 1 labels, so acyclicity forces a tree.

Conversely the edges of each labelled tree give a cycle system by the same leaf criterion. The two constructions recover their original objects. Apply CayleyCore.rootedCode at the direct spine path, count the possible functions and cancel the positive number of possible roots to obtain Cayley's formula.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CycleSystems/BookTrees.book_count_exact`
- Dependency: [D5/S3/Combinatorics/Graph/CayleyColoring/CayleyCode](../CayleyColoring/CayleyCode.md)
- Dependency: [D5/S3/Combinatorics/Graph/CycleSystems/Book](Book.md)
- Dependency: [D5/S3/Combinatorics/Graph/CycleSystems/ExclusiveLabels](ExclusiveLabels.md)
- Dependency: [D5/S3/Combinatorics/Graph/CycleSystems/GraphicCycleSystem](GraphicCycleSystem.md)
