# Moments of the first Haar column

## Abstract

The first column of a normalized Haar unitary has explicit second and fourth moments.

**Theorem 1.1 (Fourth moment of four column entries).**

Lean statement: `D5/S3/Quantum/RandomCircuits/HaarFirstColumnMoments.firstColumn_fourthMoment`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/RandomCircuits/HaarFirstColumnMoments.firstColumn_fourthMoment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let d be a positive natural number and let i, j, k, and l range over Fin d. For a unitary U on Fin d, take its entries in column zero, conjugate the entries at rows i and k, and multiply by the entries at rows j and l. Its average under normalized Haar measure is the sum of the indicators for i = j and k = l, and for i = l and k = j, divided by d(d + 1) in the complex numbers. Polarize the two-copy pure-state quadratic identity and evaluate it on two matrix units.

**Theorem 1.2 (Second moment of two column entries).**

Lean statement: `D5/S3/Quantum/RandomCircuits/HaarFirstColumnMoments.firstColumn_secondMoment`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/RandomCircuits/HaarFirstColumnMoments.firstColumn_secondMoment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let d be a positive natural number and let i and j range over Fin d. For a unitary U on Fin d, multiply the conjugate of its entry at row i, column zero, by its entry at row j, column zero. Its average under normalized Haar measure is the indicator for i = j divided by d in the complex numbers. Contract the same mixed trace identity with the identity matrix and use that the column projector squares to itself.

## References

- Truth anchor: `D5/S3/Quantum/RandomCircuits/HaarFirstColumnMoments.firstColumn_fourthMoment`
- Truth anchor: `D5/S3/Quantum/RandomCircuits/HaarFirstColumnMoments.firstColumn_secondMoment`
- Dependency: [D5/S3/Quantum/RandomCircuits/HaarTwoCopyTwirl](HaarTwoCopyTwirl.md)
