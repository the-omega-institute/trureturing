# Recovering the strength from two readout axes

## Abstract

Two calibrated rank-one readouts share a single unknown post-unitary in a binary Lüders instrument.

**Theorem 1.1 (The largest transverse quotient determines the strength).**

Lean statement: `D5/S3/Quantum/Measurement/Instruments/LudersPairedReadout.maximum_readout_quotient`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Instruments/LudersPairedReadout.maximum_readout_quotient` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The branch averages on positive X and Y form the rows of A. The calibrated Bloch Gram matrix G is positive definite for nonparallel axes. A common conjugation preserves G. For any nonzero coefficient vector, the transverse quotient is at most one minus the squared strength. A nonzero vector that cancels the longitudinal readout coordinate attains this bound, including at strengths zero and one.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/Instruments/LudersPairedReadout.maximum_readout_quotient`
- Dependency: [D5/S3/Quantum/Measurement/Instruments/LudersEquatorialStrength](LudersEquatorialStrength.md)
