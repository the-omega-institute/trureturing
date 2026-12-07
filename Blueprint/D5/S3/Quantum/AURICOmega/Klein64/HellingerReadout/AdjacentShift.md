# Exact loss for a mixture of two shifts

## Abstract

Exact loss for a mixture of two shifts.

**Theorem 1.1 (The exact distance in the parent system).**

Lean statement: `D5/S3/Quantum/AURICOmega/Klein64/HellingerReadout/AdjacentShift.adjacent_pair_shift_minimum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64/HellingerReadout/AdjacentShift.adjacent_pair_shift_minimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Average the actual readings of the two consecutive balanced pairs, then extend that target by zero to the whole parent system. The minimum squared Hellinger distance is one minus the square root of one minus the square of the unique negative eigenvalue of its square-root block. The minimum is attained. The same exact constant is a lower bound for the total variation of the target and every physical output distribution.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64/HellingerReadout/AdjacentShift.adjacent_pair_shift_minimum`
- Dependency: [D5/S3/Quantum/AURICOmega/Klein64/HellingerReadout/ThreeLabels](ThreeLabels.md)
- Dependency: [D5/S3/TotalVariation/Hellinger](../../../../TotalVariation/Hellinger.md)
