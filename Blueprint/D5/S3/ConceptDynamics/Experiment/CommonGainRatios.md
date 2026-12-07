# Joint feasibility of detector ratios

## Abstract

One reference reading gives an exact joint test for ratios with bounded errors and unknown common gain.

**Theorem 1.1 (Joint ratio feasibility at the common gain floor).**

Lean statement: `D5/S3/ConceptDynamics/Experiment/CommonGainRatios.compatible_iff`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Experiment/CommonGainRatios.compatible_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every observed ratio divides a numerator reading by the same reference reading. Assume a positive lower bound on the gain and enough clearance to keep the reference reading positive over its permitted error interval.

If the observed ratios are possible at any gain above the floor, multiply all errors and readings by the floor divided by that gain. The ratios stay fixed and the absolute error bounds still hold. The resulting reference reading lies within the reference bounds at the floor.

Conversely, one reference value in that interval must satisfy all numerator residual bounds when multiplied by their respective ratios. It determines errors that realize the ratios at the gain floor. For a fixed candidate ratio vector, all these inequalities constrain the same scalar reference value.

## References

- Truth anchor: `D5/S3/ConceptDynamics/Experiment/CommonGainRatios.compatible_iff`
