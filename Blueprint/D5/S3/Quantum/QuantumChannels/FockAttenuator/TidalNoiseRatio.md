# Maximum over positive windows

## Abstract

The ratio of weak tidal transfer to thermal loading

**Definition 1.1 (The thermal ratio).**

Lean statement: `D5/S3/Quantum/QuantumChannels/FockAttenuator/TidalNoiseRatio.ratio`

*Formalization.* `D5/S3/Quantum/QuantumChannels/FockAttenuator/TidalNoiseRatio.ratio` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

At dimensionless duration x, divide x squared by exp(x) minus one. Positive x gives a positive denominator.

**Theorem 1.2 (Unique balance root and maximum).**

Lean statement: `D5/S3/Quantum/QuantumChannels/FockAttenuator/TidalNoiseRatio.classification`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/QuantumChannels/FockAttenuator/TidalNoiseRatio.classification` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

There is a unique positive root r of 2(1−exp(−r))=r and it lies between one and two. Every positive duration x has ratio at most the ratio at r, with equality exactly at r.

The balance function is positive through x=1, strictly decreases from x=1 onward and is negative at x=2. Its sign determines the derivative of the ratio. The domain excludes zero, where the balance equation has an additional root and the formula has a zero denominator.

The maximum supplies the constant in the all-duration material-noise bound for a reciprocal near-zone tidal link. The channel model derives the dimensionless duration and its coupling and damping weights separately.

Reproducible calculation https://github.com/the-omega-institute/trureturing-experiments/blob/74eab1116970b4d369677afca0a7372cb7dfb384/experiments/quantum-geometry/interior-clock-mass/tt-reciprocal-tidal-link.md

## References

- Truth anchor: `D5/S3/Quantum/QuantumChannels/FockAttenuator/TidalNoiseRatio.classification`
- Truth anchor: `D5/S3/Quantum/QuantumChannels/FockAttenuator/TidalNoiseRatio.ratio`
