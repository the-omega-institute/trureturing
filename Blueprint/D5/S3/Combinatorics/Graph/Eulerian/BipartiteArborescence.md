# The normalized count at a fixed root

## Abstract

The normalized inward-arborescence count of a labeled Eulerian complete bipartite orientation is a Gram determinant.

**Theorem 1.1 (The count and the Gram determinant).**

$$\operatorname{A}\left(o, v\right) (\frac{2}{m})^{n-1} (\frac{2}{n})^{m-1} = \frac{\operatorname{det}\left(I + \frac{1}{nm} B^{T}B\right)}{2}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Eulerian/BipartiteArborescence.normalized_inward_count` (`✓ std3`). ∎

*Citation.* Pico Gilman (2026). *Ratios of Bounds on Arborescences*. DOI: [10.48550/arXiv.2612.00800](https://doi.org/10.48550/arXiv.2612.00800). URL: <https://arxiv.org/abs/2612.00800v1>.

*Commentary.*

Let o be an Eulerian orientation of the labeled complete bipartite graph with positive sizes n and m, and let v be any fixed vertex in either part. A(o,v) counts spanning arborescences directed toward v. B has entry +1 for a left-to-right arc and −1 for a right-to-left arc. The equality is over the rationals. The directed all-minors matrix-tree theorem gives the signed cofactor identity and the block determinant gives the displayed expression. Gilman's Eq. (14) uses the half-sign matrix and a sum of squared minors. [Eq. (14), p. 12](https://arxiv.org/pdf/2612.00800v1#page=12)

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Eulerian/BipartiteArborescence.normalized_inward_count`
- Dependency: [D5/S3/Combinatorics/Graph/DirectedAllMinorsMatrixTree](../DirectedAllMinorsMatrixTree.md)
