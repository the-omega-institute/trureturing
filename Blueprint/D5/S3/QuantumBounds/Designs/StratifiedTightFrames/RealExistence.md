# Stratified Tight Frames Real Existence

## Abstract

Givens balancing and normalization construct real unit norm tight frames.

**Definition 1.1 (normalizedColumns).**

Lean statement: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/RealExistence.normalizedColumns`

*Formalization.* `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/RealExistence.normalizedColumns` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Convert rows of constant positive column energy to vectors by dividing each column by its common norm.

**Theorem 1.2 (isUNTF_normalizedColumns).**

Lean statement: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/RealExistence.isUNTF_normalizedColumns`

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/RealExistence.isUNTF_normalizedColumns` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Orthonormal rows and constant positive column energy give a vector UNTF after normalizing columns.

**Theorem 1.3 (exists_balancedOrthonormalRows).**

Lean statement: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/RealExistence.exists_balancedOrthonormalRows`

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/RealExistence.exists_balancedOrthonormalRows` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For 0 < D ≤ N, Givens rotations produce D orthonormal real rows of length N with each column energy equal to D/N.

**Theorem 1.4 (exists_realUNTF).**

Lean statement: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/RealExistence.exists_realUNTF`

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/RealExistence.exists_realUNTF` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A real vector UNTF exists for each positive dimension and cardinality at least that dimension.

**Theorem 1.5 (exists_realFrame).**

Lean statement: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/RealExistence.exists_realFrame`

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/RealExistence.exists_realFrame` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The balanced construction gives a real UNTF synthesis matrix for every 0 < D ≤ N.

## References

- Truth anchor: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/RealExistence.exists_balancedOrthonormalRows`
- Truth anchor: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/RealExistence.exists_realFrame`
- Truth anchor: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/RealExistence.exists_realUNTF`
- Truth anchor: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/RealExistence.isUNTF_normalizedColumns`
- Truth anchor: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/RealExistence.normalizedColumns`
- Dependency: [D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Basic](Basic.md)
