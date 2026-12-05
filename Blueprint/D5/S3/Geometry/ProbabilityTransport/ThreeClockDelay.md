# Three-clock observations with an unknown delay origin

## Abstract

Fifty-five fixed population means identify a table with known margins and a shared delay offset of magnitude at most 10 to the power -10 when the highest-rate cell is positive.

**Theorem 1.1 (Local ambiguity with at most 54 adaptive readings).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/ThreeClockDelay.adaptive_readings_with_delay_not_injective`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/ThreeClockDelay.adaptive_readings_with_delay_not_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A command adds one common delay offset before applying the first-prime response. For every strictly positive real table and every offset in a closed symmetric interval of positive radius, any deterministic protocol with at most 54 exact means admits a distinct pair arbitrarily close to the original pair. The new table stays positive, keeps the same margins, and gives the same transcript. Both offsets belong to the prescribed interval, including when the original offset is at an endpoint.

Fix the commands along the observed history. Include the ten known marginal rows in a square system with 64 columns. If the system is singular, a small kernel perturbation moves the table at the original offset. If the system is invertible, moving the offset and solving the nearby system gives a continuous positive fit. In both cases the matched means reproduce the fixed history by induction.

**Theorem 1.2 (Identification from 55 specified commands).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/ThreeClockDelay.fixed_schedule_identifies`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/ThreeClockDelay.fixed_schedule_identifies` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take the 54 commands of the known-delay schedule, move its first command earlier by 2 times 10 to the power -10, and add the midpoint between the first two rate jumps. Assume the common offset has magnitude at most 10 to the power -10. For two real tables with equal margins and positive entries in the highest-rate cell, agreement at every command implies equality of the tables and their offsets.

At both early commands only the highest-rate cell contributes. Expanding the hyperbolic sine gives two equations in the top mass times the positive and negative offset exponentials. The determinant is nonzero because the commands differ. Positivity of the top mass then determines the offset. At this offset, the perturbation of the 54-row observation matrix is small enough for the known-delay fixed-margin estimate to ensure uniqueness.

The spectral interpretation uses one preparation, one common zero ordinate independent of the entire rate triple, and population means with the calibrated background subtracted. The frozen theorem D5/S3/Zeros/GRH.riemannHypothesis places the nontrivial zeros on the critical line for the phase reduction. Joint noise stability and finite-shot acquisition require further estimates.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/ThreeClockDelay.adaptive_readings_with_delay_not_injective`
- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/ThreeClockDelay.fixed_schedule_identifies`
- Dependency: [D5/S3/Geometry/ProbabilityTransport/ThreeClockDecoder](ThreeClockDecoder.md)
