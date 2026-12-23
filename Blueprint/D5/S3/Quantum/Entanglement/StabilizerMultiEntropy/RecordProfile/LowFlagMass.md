# A total budget bound for phase records

## Abstract

An orthogonal phase recorder has a total budget bound.

**Theorem 1.1 (Total nonconstant mass of a stochastic phase recorder).**

Lean statement: `D5/S3/Quantum/Entanglement/StabilizerMultiEntropy/RecordProfile/LowFlagMass.total_punctured_mass_sq_le`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/StabilizerMultiEntropy/RecordProfile/LowFlagMass.total_punctured_mass_sq_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For N labels and M possible flag values, the squared sum of absolute nonconstant coefficients is at most (N−1)(M−1)N². The constant character contributes exactly N across all flags. Orthogonality identifies the full square mass; stochastic weights have square at most themselves, and removing the constant character removes at least N²/M of the square mass. A second application of Cauchy–Schwarz converts the remaining square mass to the sum of absolute coefficients.

In the existing signed ribbon transport with invertible retained pairing and vanishing cross action on the shift image, the spectator multiplier is independent of the branch and cancels against the fully recorded norm. The bound then concerns the sum of the probability-weighted norms, not the worst occupied branch. This interpretation is written; the Lean declaration concerns the finite coefficient bound.

## References

- Truth anchor: `D5/S3/Quantum/Entanglement/StabilizerMultiEntropy/RecordProfile/LowFlagMass.total_punctured_mass_sq_le`
