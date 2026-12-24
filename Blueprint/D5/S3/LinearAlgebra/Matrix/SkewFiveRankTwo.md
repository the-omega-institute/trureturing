# A low-rank direction in a skew matrix family

## Abstract

A four-parameter family of real skew matrices of order five has a direction of rank at most two.

**Theorem 1.1 (Four real parameters suffice).**

Lean statement: `D5/S3/LinearAlgebra/Matrix/SkewFiveRankTwo.exists_nonzero_rank_le_two`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/SkewFiveRankTwo.exists_nonzero_rank_le_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let a real linear map send four-dimensional parameter vectors to skew-symmetric matrices of order five. Some nonzero parameter gives a matrix of rank at most two. The map may have a kernel, so the resulting matrix can be zero.

If every nonzero parameter gave rank four, the corresponding Pfaffian vector would span the kernel. Choose a line that the homogeneous quadratic Pfaffian family misses away from zero. Evaluation on this line identifies the parameter space with its orthogonal complement. Projecting the Pfaffian vector into that complement yields a continuous even tangent field on the three-sphere. A zero of the field contradicts the choice of line.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Matrix/SkewFiveRankTwo.exists_nonzero_rank_le_two`
- Dependency: [D5/S3/StatisticalMechanics/BoseSelectionFixedBathConstruction](../../StatisticalMechanics/BoseSelectionFixedBathConstruction.md)
- Dependency: [D5/S3/Topology/Antipodal/PairedSphereChains](../../Topology/Antipodal/PairedSphereChains.md)
