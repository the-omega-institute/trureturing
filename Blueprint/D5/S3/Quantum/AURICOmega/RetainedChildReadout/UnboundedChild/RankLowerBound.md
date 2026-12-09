# A rank lower bound from the matching trace Gram matrix

## Abstract

A rank lower bound from the matching trace Gram matrix

**Theorem 1.1 (The recovered support forces an individual rank bound).**

Lean statement: `D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/RankLowerBound.lower_bound_of_matching_gram`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/RankLowerBound.lower_bound_of_matching_gram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The source factors have a common nonzero pair sum, a plus sum scaled by 4k/(2k+1), and zero trace between paired factors. A positive semidefinite family with the same Gram data and individual ranks at most h then satisfies k+1 ≤ h. The trace identity on the support forces its dimension to be a positive multiple of 2k+1.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/RankLowerBound.lower_bound_of_matching_gram`
- Dependency: [D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/GramRelations](GramRelations.md)
- Dependency: [D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/ProjectionAlgebra](ProjectionAlgebra.md)
- Dependency: [D5/S3/Quantum/Measurements/FiniteMemoryHistoryCapacity](../../../Measurements/FiniteMemoryHistoryCapacity.md)
