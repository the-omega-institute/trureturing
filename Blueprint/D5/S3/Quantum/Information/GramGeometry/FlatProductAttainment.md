# Direct sums and relabeling of flat product matrices

## Abstract

Operations on raw matrices with flat real product statistics.

**Theorem 1.1 (Joining disjoint right-coordinate blocks preserves flatness).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/FlatProductAttainment.sum_attainment`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/FlatProductAttainment.sum_attainment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take two positive semidefinite matrices with a common left coordinate set and two right coordinate sets. Each has product quadratic value equal to the product of the squared norms. Form the block diagonal matrix on the disjoint sum of the right coordinate sets. The product value splits into the two block values. The squared trace and rank each add.

**Theorem 1.2 (Relabeling right coordinates preserves the three matrix properties).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/FlatProductAttainment.reindex_attainment`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/FlatProductAttainment.reindex_attainment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take an equivalence between right coordinate sets and use it to relabel both right indices of the raw product matrix. Positive semidefiniteness and the product quadratic law are preserved. The squared trace and rank are equal to those of the original matrix.

## References

- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/FlatProductAttainment.reindex_attainment`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/FlatProductAttainment.sum_attainment`
- Dependency: [D5/S3/Quantum/Foundation/FlatRealCompositionGram](../../Foundation/FlatRealCompositionGram.md)
