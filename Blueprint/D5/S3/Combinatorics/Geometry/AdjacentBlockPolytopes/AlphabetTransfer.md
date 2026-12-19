# Finite-alphabet aggregate length series

## Abstract

The sum of letter transfers enumerates all words of each length.

**Theorem 1.1 (Sum of ordered products).**

Lean statement: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/AlphabetTransfer.sum_wordProduct`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/AlphabetTransfer.sum_wordProduct` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xinru Jiang, Shuai Yang, Yueming Zhong (2026). *Transfer Matrices and Ehrhart Theory for Path and Cyclic Block Polytopes*. DOI: [10.48550/arXiv.2607.22008](https://doi.org/10.48550/arXiv.2607.22008). URL: <https://arxiv.org/abs/2607.22008v1>.

*Commentary.*

Independent letter choices at every position expand the corresponding power of the sum of letter transfers.

**Theorem 1.2 (Aggregate path coefficients).**

Lean statement: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/AlphabetTransfer.coeff_alphabetPathSeries`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/AlphabetTransfer.coeff_alphabetPathSeries` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xinru Jiang, Shuai Yang, Yueming Zhong (2026). *Transfer Matrices and Ehrhart Theory for Path and Cyclic Block Polytopes*. DOI: [10.48550/arXiv.2607.22008](https://doi.org/10.48550/arXiv.2607.22008). URL: <https://arxiv.org/abs/2607.22008v1>.

*Commentary.*

The coefficient sums the path observations of all words of that length. The common height bound and positive block size identify these observations with the path lattice counts.

**Theorem 1.3 (Aggregate cycle coefficients).**

Lean statement: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/AlphabetTransfer.coeff_alphabetCycleSeries`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/AlphabetTransfer.coeff_alphabetCycleSeries` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xinru Jiang, Shuai Yang, Yueming Zhong (2026). *Transfer Matrices and Ehrhart Theory for Path and Cyclic Block Polytopes*. DOI: [10.48550/arXiv.2607.22008](https://doi.org/10.48550/arXiv.2607.22008). URL: <https://arxiv.org/abs/2607.22008v1>.

*Commentary.*

The coefficient sums the traces of all ordered products at that length, starting at three edges for labeled cycles.

**Theorem 1.4 (Common denominator).**

Lean statement: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/AlphabetTransfer.alphabet_path_cycle_rational`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/AlphabetTransfer.alphabet_path_cycle_rational` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xinru Jiang, Shuai Yang, Yueming Zhong (2026). *Transfer Matrices and Ehrhart Theory for Path and Cyclic Block Polytopes*. DOI: [10.48550/arXiv.2607.22008](https://doi.org/10.48550/arXiv.2607.22008). URL: <https://arxiv.org/abs/2607.22008v1>.

*Commentary.*

The finite transfer resolvent gives both series the determinant denominator of the aggregate matrix. Its constant term is one.

## References

- Truth anchor: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/AlphabetTransfer.alphabet_path_cycle_rational`
- Truth anchor: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/AlphabetTransfer.coeff_alphabetCycleSeries`
- Truth anchor: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/AlphabetTransfer.coeff_alphabetPathSeries`
- Truth anchor: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/AlphabetTransfer.sum_wordProduct`
- Dependency: [D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/PeriodicTransfer](PeriodicTransfer.md)
