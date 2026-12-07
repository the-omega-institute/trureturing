# Single-point deletion in planar digital homotopy

## Abstract

A finite 1-reducible planar digital image admits a one-point deletion whose inclusion is a 1-homotopy equivalence, with one time step on each side.

**Definition 1.1 (Coordinate adjacency).**

Lean statement: `D5/S3/Topology/DigitalHomotopy/LeeStaeckerQuestion74.coordinateAdjacent`

*Formalization.* `D5/S3/Topology/DigitalHomotopy/LeeStaeckerQuestion74.coordinateAdjacent` (`✓ std3`).

*Citation.* Dae-Woong Lee and P. Christopher Staecker (2025). *Homotopy equivalence of digital pictures in ℤ²*. DOI: [10.48550/arXiv.2509.03023](https://doi.org/10.48550/arXiv.2509.03023). URL: <https://arxiv.org/html/2509.03023v2#S7.Thmthm4>.

*Commentary.*

Each integer coordinate changes by at most one, with at most u changed coordinates. This relation includes equality. On the plane, the choices u = 1 and u = 2 give 4-adjacency and 8-adjacency, respectively.

**Definition 1.2 (Finite digital homotopy).**

Lean statement: `D5/S3/Topology/DigitalHomotopy/LeeStaeckerQuestion74.HomotopyIn`

*Formalization.* `D5/S3/Topology/DigitalHomotopy/LeeStaeckerQuestion74.HomotopyIn` (`✓ std3`).

*Citation.* Dae-Woong Lee and P. Christopher Staecker (2025). *Homotopy equivalence of digital pictures in ℤ²*. DOI: [10.48550/arXiv.2509.03023](https://doi.org/10.48550/arXiv.2509.03023). URL: <https://arxiv.org/html/2509.03023v2#S7.Thmthm4>.

*Commentary.*

An n-step homotopy has n + 1 adjacency-preserving maps with the specified endpoints. For each source point its images in consecutive slices are adjacent in the target.

**Definition 1.3 (Reducibility).**

Lean statement: `D5/S3/Topology/DigitalHomotopy/LeeStaeckerQuestion74.OneReducible`

*Formalization.* `D5/S3/Topology/DigitalHomotopy/LeeStaeckerQuestion74.OneReducible` (`✓ std3`).

*Citation.* Dae-Woong Lee and P. Christopher Staecker (2025). *Homotopy equivalence of digital pictures in ℤ²*. DOI: [10.48550/arXiv.2509.03023](https://doi.org/10.48550/arXiv.2509.03023). URL: <https://arxiv.org/html/2509.03023v2#S7.Thmthm4>.

*Commentary.*

A strictly smaller finite digital image with its own coordinate adjacency witnesses reducibility when there are continuous maps in both directions whose composites are 1-homotopic to the identities.

**Theorem 1.4 (The literal inclusion is a homotopy equivalence).**

Lean statement: `D5/S3/Topology/DigitalHomotopy/LeeStaeckerQuestion74.question74`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/DigitalHomotopy/LeeStaeckerQuestion74.question74` (`✓ std3`). ∎

*Resolves.* `Problems/lee-staecker-2025-question-7-4` (proved) by `D5/S3/Topology/DigitalHomotopy/LeeStaeckerQuestion74.question74`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"lee-staecker-2025-question-7-4","declaration_gid":"D5/S3/Topology/DigitalHomotopy/LeeStaeckerQuestion74.question74","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Dae-Woong Lee and P. Christopher Staecker (2025). *Homotopy equivalence of digital pictures in ℤ²*. DOI: [10.48550/arXiv.2509.03023](https://doi.org/10.48550/arXiv.2509.03023). URL: <https://arxiv.org/html/2509.03023v2#S7.Thmthm4>.

*Commentary.*

For any finite 1-reducible planar digital image X, there is a point p such that the literal inclusion of X with p removed has a continuous homotopy inverse. On X and on the punctured image, the homotopies from the respective identities to the composites each have one step. This answers Lee and Staecker's Question 7.4.

Follow the homotopy from the identity to the composite through a smaller image, which is non-surjective. The slice immediately before the first non-surjective slice is a bijection of the finite image. It induces an injection on the finite set of ordered adjacent pairs. Surjectivity on those pairs gives continuity of its inverse.

Precompose the first non-surjective slice with that inverse to obtain a non-surjective map pointwise adjacent to the identity. Choose an omitted point p. The same map takes values in the image with p removed and preserves its inherited adjacency. Its composite with the inclusion satisfies the one-step condition on X, and its restriction satisfies the same condition on the punctured image.

## References

- Truth anchor: `D5/S3/Topology/DigitalHomotopy/LeeStaeckerQuestion74.HomotopyIn`
- Truth anchor: `D5/S3/Topology/DigitalHomotopy/LeeStaeckerQuestion74.OneReducible`
- Truth anchor: `D5/S3/Topology/DigitalHomotopy/LeeStaeckerQuestion74.coordinateAdjacent`
- Truth anchor: `D5/S3/Topology/DigitalHomotopy/LeeStaeckerQuestion74.question74`
