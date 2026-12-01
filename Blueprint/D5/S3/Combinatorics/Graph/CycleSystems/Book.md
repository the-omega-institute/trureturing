# Circuits of a book graph

## Abstract

The common spine edge and the two-edge paths through the page vertices partition the edges.

**Definition 1.1 (The book of order n).**

Lean statement: `D5/S3/Combinatorics/Graph/CycleSystems/Book.bookOn`

*Formalization.* `D5/S3/Combinatorics/Graph/CycleSystems/Book.bookOn` (`✓ std3`).

*Citation.* Scott Corry, Anton Dochtermann, Solís McClain, David Perkinson and Lixing Yi (2025). *Cycle systems, coparking functions, and h-vectors of matroids*. DOI: [10.48550/arXiv.2509.11460](https://doi.org/10.48550/arXiv.2509.11460). URL: <https://arxiv.org/html/2509.11460v1#S6.Thmthm5.p1.1>.

*Commentary.*

For n at least three, bookOn n has a common spine edge and n − 2 triangular pages. The page tips are distinct and have degree two. The spine edge itself is one path between the two spine vertices.

A circuit contains exactly two distinct spine-to-spine paths. A circuit that reaches a tip must use both of its incident edges, and degree two at a spine vertex then forces exactly two paths. Conversely two distinct paths give a triangle or a quadrilateral. This partitions every cycle-system member into whole path blocks.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CycleSystems/Book.bookOn`
- Dependency: [D5/S3/Combinatorics/Graph/CycleSystems/GraphicCycleSystem](GraphicCycleSystem.md)
