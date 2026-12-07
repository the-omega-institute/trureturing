# Exact loss for a mixture of two shifts

## Abstract

Exact loss for a mixture of two shifts.

**Theorem 1.1 (The target law of the mixture).**

Lean statement: `D5/S3/Quantum/AURICOmega/Klein64/HellingerReadout/AdjacentShift.adjacent_pair_mixture`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64/HellingerReadout/AdjacentShift.adjacent_pair_mixture` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two probability tables come from consecutive balanced pairs of parent labels. Averaging them gives the three-label target.

**Theorem 1.2 (The exact distance in the parent system).**

Lean statement: `D5/S3/Quantum/AURICOmega/Klein64/HellingerReadout/AdjacentShift.adjacent_pair_shift_minimum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64/HellingerReadout/AdjacentShift.adjacent_pair_shift_minimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Extend the three-label target by zero to the whole parent system. The minimum squared Hellinger distance is one minus the square root of one minus the square of the unique negative eigenvalue of its square-root block. The bound is attained.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64/HellingerReadout/AdjacentShift.adjacent_pair_mixture`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64/HellingerReadout/AdjacentShift.adjacent_pair_shift_minimum`
- Dependency: [D5/S3/Quantum/AURICOmega/Klein64/HellingerReadout/ThreeLabels](ThreeLabels.md)
