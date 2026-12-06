# Sharp tagged-clock correlation from two probabilities

## Abstract

How much can two interference probabilities tell us about a binary preparation tag?

**Definition 1.1 (Amplitudes for one preparation flag).**

Lean statement: `D5/S3/Quantum/Measurement/Clock/TaggedInterferenceContrast.Branch`

*Formalization.* `D5/S3/Quantum/Measurement/Clock/TaggedInterferenceContrast.Branch` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a clock involution X exchanging orthogonal rays u and v, decompose a purification at fixed flag into its two ray amplitudes and its positive and negative residual eigenspaces. Their squared norms are the corresponding probability masses. A complex environment uses its real inner product. The two residual spaces can be embedded in a common space by adding zero coordinates.

**Definition 1.2 (Probability of the flag).**

Lean statement: `D5/S3/Quantum/Measurement/Clock/TaggedInterferenceContrast.weight`

*Formalization.* `D5/S3/Quantum/Measurement/Clock/TaggedInterferenceContrast.weight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The sum of the four squared norms gives the unnormalized flag weight. The two branches together have weight one.

**Definition 1.3 (Clock response in one branch).**

Lean statement: `D5/S3/Quantum/Measurement/Clock/TaggedInterferenceContrast.readout`

*Formalization.* `D5/S3/Quantum/Measurement/Clock/TaggedInterferenceContrast.readout` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The expectation of X in this branch is twice the real inner product of the exchanged amplitudes plus positive residual mass minus negative residual mass. Subtracting the two branch readouts gives the clock–flag correlation.

**Definition 1.4 (First interference probability).**

Lean statement: `D5/S3/Quantum/Measurement/Clock/TaggedInterferenceContrast.probU`

*Formalization.* `D5/S3/Quantum/Measurement/Clock/TaggedInterferenceContrast.probU` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Sum the squared amplitudes of the first ray across both flags. The measurement traces out the flag.

**Definition 1.5 (Second interference probability).**

Lean statement: `D5/S3/Quantum/Measurement/Clock/TaggedInterferenceContrast.probV`

*Formalization.* `D5/S3/Quantum/Measurement/Clock/TaggedInterferenceContrast.probV` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Sum the squared amplitudes of the second ray across both flags.

**Theorem 1.6 (Universal bound and simultaneous balanced attainment).**

Lean statement: `D5/S3/Quantum/Measurement/Clock/TaggedInterferenceContrast.sharp`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Clock/TaggedInterferenceContrast.sharp` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Given measured probabilities p and q, the absolute correlation is at most 1−(√p−√q)². Cauchy–Schwarz bounds the two coherences by √(pq) before the residual probability 1−p−q is added. For p,q≥0 and p+q≤1 take x=√(p/2), y=√(q/2), z=√((1−p−q)/2). Opposite flags have amplitudes (x,y,z,0) and (x,−y,0,z). Each has mass one half, their unflagged readouts cancel, and the correlation reaches the bound. This construction covers zero probabilities and p+q=1. It proves sharpness from these two probabilities alone. The chamber application uses p=9/16 and q=1/16, giving correlation 3/4. Translating that value to a mass contrast requires independent source calibration and conditional independence.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/Clock/TaggedInterferenceContrast.Branch`
- Truth anchor: `D5/S3/Quantum/Measurement/Clock/TaggedInterferenceContrast.probU`
- Truth anchor: `D5/S3/Quantum/Measurement/Clock/TaggedInterferenceContrast.probV`
- Truth anchor: `D5/S3/Quantum/Measurement/Clock/TaggedInterferenceContrast.readout`
- Truth anchor: `D5/S3/Quantum/Measurement/Clock/TaggedInterferenceContrast.sharp`
- Truth anchor: `D5/S3/Quantum/Measurement/Clock/TaggedInterferenceContrast.weight`
