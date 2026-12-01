# A windmill refutes book maximality

## Abstract

The connected triangular windmill on 49 vertices has strictly more cycle systems than the 49-vertex book.

**Definition 1.1 (The maximality clause).**

Lean statement: `D5/S3/Combinatorics/Graph/CycleSystems/CorryConjecture65.Conjecture65Maximality`

*Formalization.* `D5/S3/Combinatorics/Graph/CycleSystems/CorryConjecture65.Conjecture65Maximality` (`✓ std3`).

*Citation.* Scott Corry, Anton Dochtermann, Solís McClain, David Perkinson and Lixing Yi (2025). *Cycle systems, coparking functions, and h-vectors of matroids*. DOI: [10.48550/arXiv.2509.11460](https://doi.org/10.48550/arXiv.2509.11460). URL: <https://arxiv.org/html/2509.11460v1#S6.Thmthm5.p1.1>.

*Commentary.*

For every n at least three, every finite vertex type of cardinality n and every simple graph on it are quantified. The comparison makes no connectedness assumption on the competing graph.

**Definition 1.2 (Conjecture 6.5).**

Lean statement: `D5/S3/Combinatorics/Graph/CycleSystems/CorryConjecture65.claim`

*Formalization.* `D5/S3/Combinatorics/Graph/CycleSystems/CorryConjecture65.claim` (`✓ std3`).

*Citation.* Scott Corry, Anton Dochtermann, Solís McClain, David Perkinson and Lixing Yi (2025). *Cycle systems, coparking functions, and h-vectors of matroids*. DOI: [10.48550/arXiv.2509.11460](https://doi.org/10.48550/arXiv.2509.11460). URL: <https://arxiv.org/html/2509.11460v1#S6.Thmthm5.p1.1>.

*Commentary.*

The claim conjoins the exact count for the n-vertex book for every n at least three with the maximality clause over all n-vertex simple graphs.

**Theorem 1.3 (Refutation of Conjecture 6.5).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CycleSystems/CorryConjecture65.result` (`✓ std3`). ∎

*Resolves.* `Problems/corry-et-al-2025-book-cycle-system-maximality` (refuted) by `D5/S3/Combinatorics/Graph/CycleSystems/CorryConjecture65.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"corry-et-al-2025-book-cycle-system-maximality","declaration_gid":"D5/S3/Combinatorics/Graph/CycleSystems/CorryConjecture65.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Scott Corry, Anton Dochtermann, Solís McClain, David Perkinson and Lixing Yi (2025). *Cycle systems, coparking functions, and h-vectors of matroids*. DOI: [10.48550/arXiv.2509.11460](https://doi.org/10.48550/arXiv.2509.11460). URL: <https://arxiv.org/html/2509.11460v1#S6.Thmthm5.p1.1>.

*Commentary.*

The 24-blade triangular windmill is connected and has 49 vertices. Its 276 independent Boolean choices give at least 2^276 = 64^46 cycle systems. The book count at order 49 is 48^46. The strict inequality refutes maximality and hence the conjunction.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CycleSystems/CorryConjecture65.Conjecture65Maximality`
- Truth anchor: `D5/S3/Combinatorics/Graph/CycleSystems/CorryConjecture65.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/CycleSystems/CorryConjecture65.result`
- Dependency: [D5/S3/Combinatorics/Graph/CycleSystems/BookTrees](BookTrees.md)
- Dependency: [D5/S3/Combinatorics/Graph/CycleSystems/Windmill](Windmill.md)
