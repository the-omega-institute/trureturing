# Classification at maximum Boolean 2-dimension

## Abstract

Classification at maximum Boolean 2-dimension

**Theorem 1.1 (A chain and isolated points).**

Lean statement: `D5/S3/Combinatorics/Poset/HypercubeHeight/DimensionClassification.chain_with_isolated_points_of_extremal_vertical_prime`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Poset/HypercubeHeight/DimensionClassification.chain_with_isolated_points_of_extremal_vertical_prime` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Paul Bastide, Jędrzej Hodor, Hoang La, William T. Trotter (2025). *Cube height, cube width and related extremal problems for posets*. DOI: [10.48550/arXiv.2510.00928](https://doi.org/10.48550/arXiv.2510.00928). URL: <https://arxiv.org/abs/2510.00928v1>.

*Acknowledgement.* William T. Trotter Jr. (1975). *Embedding finite posets in cubes*. DOI: [10.1016/0012-365X(75)90031-X](https://doi.org/10.1016/0012-365X(75)90031-X). URL: <https://trotter.math.gatech.edu/papers/7.pdf>.

*Commentary.*

Parallel Pair nests maximal strict downsets. If all coincide and there is a strict comparable pair, the nonmaximal and maximal points form a nontrivial ordinal cut. With a least strict downset and a larger one, omitting a coordinate excludes two distinct strict supersets. The Two Down condition and the absence of a cut then force one nontrivial chain component and isolated points.

**Theorem 1.2 (Extremal 2-dimension).**

Lean statement: `D5/S3/Combinatorics/Poset/HypercubeHeight/DimensionClassification.extremalDimensionClassification`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Poset/HypercubeHeight/DimensionClassification.extremalDimensionClassification` (`✓ std3`). ∎

*Citation.* Paul Bastide, Jędrzej Hodor, Hoang La, William T. Trotter (2025). *Cube height, cube width and related extremal problems for posets*. DOI: [10.48550/arXiv.2510.00928](https://doi.org/10.48550/arXiv.2510.00928). URL: <https://arxiv.org/abs/2510.00928v1>.

*Commentary.*

The known dimension classification states that a nonempty finite poset has 2-dimension equal to its cardinality precisely when it is an ordinal stack of the listed blocks. Split a nontrivial ordinal cut and apply induction to both summands. For an ordinal-prime poset use the antichain test or the chain and isolated points description with coordinate compression.

## References

- Truth anchor: `D5/S3/Combinatorics/Poset/HypercubeHeight/DimensionClassification.chain_with_isolated_points_of_extremal_vertical_prime`
- Truth anchor: `D5/S3/Combinatorics/Poset/HypercubeHeight/DimensionClassification.extremalDimensionClassification`
- Dependency: [D5/S3/Combinatorics/Poset/HypercubeHeight/DimensionBlocks](DimensionBlocks.md)
