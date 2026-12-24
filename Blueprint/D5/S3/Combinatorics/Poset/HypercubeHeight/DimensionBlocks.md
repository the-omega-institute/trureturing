# Boolean 2-dimension of the blocks

## Abstract

Boolean 2-dimension of the blocks

**Theorem 1.1 (Dimension of an ordinal sum).**

Lean statement: `D5/S3/Combinatorics/Poset/HypercubeHeight/DimensionBlocks.dimension_ordinalSum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Poset/HypercubeHeight/DimensionBlocks.dimension_ordinalSum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Paul Bastide, Jędrzej Hodor, Hoang La, William T. Trotter (2025). *Cube height, cube width and related extremal problems for posets*. DOI: [10.48550/arXiv.2510.00928](https://doi.org/10.48550/arXiv.2510.00928). URL: <https://arxiv.org/abs/2510.00928v1>.

*Acknowledgement.* William T. Trotter Jr. (1975). *Embedding finite posets in cubes*. DOI: [10.1016/0012-365X(75)90031-X](https://doi.org/10.1016/0012-365X(75)90031-X). URL: <https://trotter.math.gatech.edu/papers/7.pdf>.

*Commentary.*

The full lower-image union and its complement in the upper images provide the two lower bounds. Disjoint optimal embeddings give equality when the lower summand has no greatest element.

**Theorem 1.2 (Antichains in the Boolean cube).**

Lean statement: `D5/S3/Combinatorics/Poset/HypercubeHeight/DimensionBlocks.admitsDimension_antichain_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Poset/HypercubeHeight/DimensionBlocks.admitsDimension_antichain_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Paul Bastide, Jędrzej Hodor, Hoang La, William T. Trotter (2025). *Cube height, cube width and related extremal problems for posets*. DOI: [10.48550/arXiv.2510.00928](https://doi.org/10.48550/arXiv.2510.00928). URL: <https://arxiv.org/abs/2510.00928v1>.

*Commentary.*

By Sperner's bound an r-element antichain embeds in the n-cube precisely when r is at most the size of its middle layer. This isolates sizes two, three and four for nonempty antichains of extremal 2-dimension.

**Theorem 1.3 (Extremal block stacks).**

Lean statement: `D5/S3/Combinatorics/Poset/HypercubeHeight/DimensionBlocks.dimension_blockStack`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Poset/HypercubeHeight/DimensionBlocks.dimension_blockStack` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Paul Bastide, Jędrzej Hodor, Hoang La, William T. Trotter (2025). *Cube height, cube width and related extremal problems for posets*. DOI: [10.48550/arXiv.2510.00928](https://doi.org/10.48550/arXiv.2510.00928). URL: <https://arxiv.org/abs/2510.00928v1>.

*Acknowledgement.* William T. Trotter Jr. (1975). *Embedding finite posets in cubes*. DOI: [10.1016/0012-365X(75)90031-X](https://doi.org/10.1016/0012-365X(75)90031-X). URL: <https://trotter.math.gatech.edu/papers/7.pdf>.

*Commentary.*

The block list is A₃, A₄, C₂ disjoint from A₂ and Lₘ for m ≥ 2. Each block has dimension equal to its cardinality, including A₂ as L₂. Additivity gives the same equality for a finite ordinal stack, including the empty stack.

## References

- Truth anchor: `D5/S3/Combinatorics/Poset/HypercubeHeight/DimensionBlocks.admitsDimension_antichain_iff`
- Truth anchor: `D5/S3/Combinatorics/Poset/HypercubeHeight/DimensionBlocks.dimension_blockStack`
- Truth anchor: `D5/S3/Combinatorics/Poset/HypercubeHeight/DimensionBlocks.dimension_ordinalSum`
- Dependency: [D5/S3/Combinatorics/Poset/HypercubeHeight/Embedding](Embedding.md)
