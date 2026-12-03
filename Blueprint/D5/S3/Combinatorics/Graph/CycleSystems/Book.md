# Circuits of a book graph

## Abstract

The common spine edge and the two-edge paths through the page vertices partition the edges.

**Definition 1.1 (The graph on the nested option carrier).**

$$\begin{aligned}\forall m: \mathbb{N}, \operatorname{book} (m): \operatorname{SimpleGraph} (\operatorname{Option} (\operatorname{Option} (\operatorname{Fin} (m))))\\(\operatorname{book} (m)).\operatorname{Adj} x y := \operatorname{match} x, y \operatorname{with}\\| \operatorname{none}, \operatorname{none} \mapsto \operatorname{False}\\| \operatorname{none}, \operatorname{some} i \mapsto \operatorname{True}\\| \operatorname{some} i, \operatorname{none} \mapsto \operatorname{True}\\| \operatorname{some} i, \operatorname{some} j \mapsto i = \operatorname{none} \iff j \neq \operatorname{none}\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/Graph/CycleSystems/Book.book` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Scott Corry, Anton Dochtermann, Solís McClain, David Perkinson and Lixing Yi (2025). *Cycle systems, coparking functions, and h-vectors of matroids*. DOI: [10.48550/arXiv.2509.11460](https://doi.org/10.48550/arXiv.2509.11460). URL: <https://arxiv.org/html/2509.11460v1#S6.Thmthm5.p1.1>.

*Commentary.*

The two spine vertices are none and some none. The tip with index i is some (some i). The direct spine path has label none in Option (Fin m), and the path through tip i has label some i.

**Definition 1.2 (The book of order n).**

$$\forall n: \mathbb{N}, \operatorname{bookOn} (n): \operatorname{SimpleGraph} (\operatorname{Option} (\operatorname{Option} (\operatorname{Fin} (n - 2)))) := \operatorname{book} (n - 2)$$

*Formalization.* `D5/S3/Combinatorics/Graph/CycleSystems/Book.bookOn` (`✓ std3`).

*Citation.* Scott Corry, Anton Dochtermann, Solís McClain, David Perkinson and Lixing Yi (2025). *Cycle systems, coparking functions, and h-vectors of matroids*. DOI: [10.48550/arXiv.2509.11460](https://doi.org/10.48550/arXiv.2509.11460). URL: <https://arxiv.org/html/2509.11460v1#S6.Thmthm5.p1.1>.

*Commentary.*

For n at least three, bookOn n has a common spine edge and n − 2 triangular pages. The page tips are distinct and have degree two. The spine edge itself is one path between the two spine vertices.

A circuit contains exactly two distinct spine-to-spine paths. A circuit that reaches a tip must use both of its incident edges, and degree two at a spine vertex then forces exactly two paths. Conversely two distinct paths give a triangle or a quadrilateral. This partitions every cycle-system member into whole path blocks.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CycleSystems/Book.book`
- Truth anchor: `D5/S3/Combinatorics/Graph/CycleSystems/Book.bookOn`
- Dependency: [D5/S3/Combinatorics/Graph/CycleSystems/GraphicCycleSystem](GraphicCycleSystem.md)
