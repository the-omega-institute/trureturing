# Coherent phase reconstruction in the double-swap chart

## Abstract

Coherent phase reconstruction in the double-swap chart

**Theorem 1.1 (The positive gap identities characterize four distinct phases).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapPhaseConverse.phase_equivalence`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapPhaseConverse.phase_equivalence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact identities force all four gaps below or at the antipodal cap. Real square roots reconstruct the actual ordered reflected pairs, including the vanishing real-part endpoint, and the four labels are distinct.

**Theorem 1.2 (Only common sign and conjugation are left undetermined).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapPhaseConverse.orbit_unique`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapPhaseConverse.orbit_unique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The real parts share a common sign choice, and the imaginary parts independently share a common sign choice. These are the two gauge symmetries. This does not identify the original oriented source tensor or impose stationarity.

**Theorem 1.3 (A source overlap condition excludes all subquarter errors).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapPhaseConverse.source_screen`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapPhaseConverse.source_screen` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the second cross gap is already at least three quarters at the first cross gap's zero, it cannot be within the coherent cap at any positive-gap scale. The denominator-free form uses only the two fixed squared overlaps, without solving for a twist or a quartic.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapPhaseConverse.orbit_unique`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapPhaseConverse.phase_equivalence`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapPhaseConverse.source_screen`
