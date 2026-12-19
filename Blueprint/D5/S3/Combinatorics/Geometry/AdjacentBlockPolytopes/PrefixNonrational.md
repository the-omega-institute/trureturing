# Infinite path prefixes over two capacities

## Abstract

An infinite binary capacity word can have a nonrational path-prefix lattice series.

**Theorem 1.1 (Prefixes distinguish capacity words).**

Lean statement: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/PrefixNonrational.binaryPrefixSeries_injective`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/PrefixNonrational.binaryPrefixSeries_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xinru Jiang, Shuai Yang, Yueming Zhong (2026). *Transfer Matrices and Ehrhart Theory for Path and Cyclic Block Polytopes*. DOI: [10.48550/arXiv.2607.22008](https://doi.org/10.48550/arXiv.2607.22008). URL: <https://arxiv.org/abs/2607.22008v1>.

*Commentary.*

At block size one and dilation one, a first differing terminal capacity gives different counts. The larger capacity allows the assignment with terminal height two and all earlier heights zero, in addition to every assignment for the smaller capacity.

**Theorem 1.2 (Existence of a nonrational prefix series).**

Lean statement: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/PrefixNonrational.exists_nonrational_binaryPrefix`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/PrefixNonrational.exists_nonrational_binaryPrefix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xinru Jiang, Shuai Yang, Yueming Zhong (2026). *Transfer Matrices and Ehrhart Theory for Path and Cyclic Block Polytopes*. DOI: [10.48550/arXiv.2607.22008](https://doi.org/10.48550/arXiv.2607.22008). URL: <https://arxiv.org/abs/2607.22008v1>.

*Commentary.*

Binary words are uncountable by diagonalization. Rational series over the rationals are determined by pairs of rational polynomials with a nonzero denominator, so they cannot contain every series in this injective family.

## References

- Truth anchor: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/PrefixNonrational.binaryPrefixSeries_injective`
- Truth anchor: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/PrefixNonrational.exists_nonrational_binaryPrefix`
- Dependency: [D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/PeriodicTransfer](PeriodicTransfer.md)
