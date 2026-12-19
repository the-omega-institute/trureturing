# Periodic residues by edge length

## Abstract

All path and labeled cycle residue series share a visible period determinant denominator.

**Theorem 1.1 (Common determinant denominator).**

Lean statement: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/PeriodicTransfer.periodic_residue_rational`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/PeriodicTransfer.periodic_residue_rational` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xinru Jiang, Shuai Yang, Yueming Zhong (2026). *Transfer Matrices and Ehrhart Theory for Path and Cyclic Block Polytopes*. DOI: [10.48550/arXiv.2607.22008](https://doi.org/10.48550/arXiv.2607.22008). URL: <https://arxiv.org/abs/2607.22008v1>.

*Commentary.*

Fix the block size and the common height bound, and take a nonempty period of integer thresholds at a fixed dilation. If M is the product of the transfer matrices of one period of length p, a common visible denominator in the edge-length variable y is det(I−y^p M). Its constant term is one and cancellation may occur. Multiplying either residue series by this polynomial gives a polynomial numerator. The proof observes powers of M with the residue prefix product and uses the finite transfer resolvent.

**Theorem 1.2 (Path residue coefficients).**

Lean statement: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/PeriodicTransfer.coeff_pathResidue`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/PeriodicTransfer.coeff_pathResidue` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xinru Jiang, Shuai Yang, Yueming Zhong (2026). *Transfer Matrices and Ehrhart Theory for Path and Cyclic Block Polytopes*. DOI: [10.48550/arXiv.2607.22008](https://doi.org/10.48550/arXiv.2607.22008). URL: <https://arxiv.org/abs/2607.22008v1>.

*Commentary.*

For residue r, the coefficient at length kp+r is the ordered path product for k full periods followed by the first r letters. The series has zero constant coefficient because a path starts with at least one edge.

**Theorem 1.3 (Cycle residue coefficients).**

Lean statement: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/PeriodicTransfer.coeff_cycleResidue`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/PeriodicTransfer.coeff_cycleResidue` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xinru Jiang, Shuai Yang, Yueming Zhong (2026). *Transfer Matrices and Ehrhart Theory for Path and Cyclic Block Polytopes*. DOI: [10.48550/arXiv.2607.22008](https://doi.org/10.48550/arXiv.2607.22008). URL: <https://arxiv.org/abs/2607.22008v1>.

*Commentary.*

For residue r, the coefficient at length kp+r is the trace obtained by closing the fixed-phase prefix of k full periods followed by the first r letters. Lengths below three are omitted. Residue zero closes whole periods. At nonzero residue the terminal prefix factor remains and the cyclic labeling need not be periodic under rotation by p.

**Theorem 1.4 (Support of the residue series).**

Lean statement: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/PeriodicTransfer.coeff_periodicResidue_other`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/PeriodicTransfer.coeff_periodicResidue_other` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xinru Jiang, Shuai Yang, Yueming Zhong (2026). *Transfer Matrices and Ehrhart Theory for Path and Cyclic Block Polytopes*. DOI: [10.48550/arXiv.2607.22008](https://doi.org/10.48550/arXiv.2607.22008). URL: <https://arxiv.org/abs/2607.22008v1>.

*Commentary.*

Both series have zero coefficient at every edge length outside the specified residue.

**Theorem 1.5 (Rationality of the ordered word series).**

Lean statement: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/PeriodicTransfer.periodic_wordSeries_rational`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/PeriodicTransfer.periodic_wordSeries_rational` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xinru Jiang, Shuai Yang, Yueming Zhong (2026). *Transfer Matrices and Ehrhart Theory for Path and Cyclic Block Polytopes*. DOI: [10.48550/arXiv.2607.22008](https://doi.org/10.48550/arXiv.2607.22008). URL: <https://arxiv.org/abs/2607.22008v1>.

*Commentary.*

The common determinant rationality applies directly to the series of ordered path observations and labeled cyclic traces, with coefficients zero off the specified residue and below the respective minimum lengths. Under the positive block size, positive active capacities and common height bound of WordTransfer, these are actual lattice counts at the fixed nonnegative integer dilation.

## References

- Truth anchor: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/PeriodicTransfer.coeff_cycleResidue`
- Truth anchor: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/PeriodicTransfer.coeff_pathResidue`
- Truth anchor: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/PeriodicTransfer.coeff_periodicResidue_other`
- Truth anchor: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/PeriodicTransfer.periodic_residue_rational`
- Truth anchor: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/PeriodicTransfer.periodic_wordSeries_rational`
- Dependency: [D5/S1/Recurrence/FiniteTransferSeries](../../../../S1/Recurrence/FiniteTransferSeries.md)
- Dependency: [D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/WordTransfer](WordTransfer.md)
