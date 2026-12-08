# Double-swap reflection: exact signal and nonzero scale polynomial

## Abstract

Double-swap reflection: exact signal and nonzero scale polynomial

**Theorem 1.1 (The four reflected phase deficits recover the coherent signal).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapScale.reflectedSignal_recovery`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapScale.reflectedSignal_recovery` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The denominator factors as twice the signal times the square of the difference of the real parts of the two conjugate phase pairs. Thus actual distinct pairs give a positive denominator.

**Theorem 1.2 (The literal four-lane deficit equation has at most two scales).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapScale.physicalResidual_atMostTwo`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapScale.physicalResidual_atMostTwo` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The source overlaps obey the exact reflected chord identity. Vanishing of all three scalar coefficients first forces the product of the two within-pair overlaps above one third, then a positive square identity gives a contradiction. The native at-most-two theorem starts from the stated scalar hypotheses; the spinor transport and free-ratio classification are separate.

**Theorem 1.3 (An intensity-line direction has strictly negative determinant).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapScale.detDirection_neg`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapScale.detDirection_neg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The nonzero direction orthogonal to a real positive definite intensity has negative determinant. Consequently a real affine line of fixed intensities meets determinant one in at most two points.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapScale.detDirection_neg`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapScale.physicalResidual_atMostTwo`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapScale.reflectedSignal_recovery`
