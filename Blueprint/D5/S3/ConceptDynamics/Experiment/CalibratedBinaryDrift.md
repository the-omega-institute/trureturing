# Distance to a calibrated binary channel

## Abstract

An exact total variation budget for the shared binary detector channel.

**Theorem 1.1 (Sharp detector-law tolerance at calibrated click rates).**

Lean statement: `D5/S3/ConceptDynamics/Experiment/CalibratedBinaryDrift.within_budget_iff`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Experiment/CalibratedBinaryDrift.within_budget_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Hold the low-preparation detector law fixed. A shared channel with some ordered pair of allowed click probabilities can reproduce a high-preparation law within the prescribed total variation budget exactly when the budget covers the larger of the two summed bin defects. Sum the positive amounts below the lower bounds and above the upper bounds separately. A low click endpoint of zero makes each upper bound one.

Equal total mass makes each directional mass change equal to total variation. It therefore bounds each summed defect. Clip the high law into the allowed intervals, then restore unit mass by interpolating toward the lower or upper endpoint vector. The low law lies in the box and gives the required aggregate capacity. The triangle inequality bounds the cost by the larger defect, and the endpoint feasibility theorem recovers the shared channel.

An independently calibrated apparatus drift bound can be compared with this distance. The rational replay constructs a minimizer and cross-checks the distance by grid enumeration. The finite-count replay gives a lower bound for a prespecified event under its synthetic sampling design.

Independent replay https://github.com/the-omega-institute/trureturing-experiments/pull/1718

## References

- Truth anchor: `D5/S3/ConceptDynamics/Experiment/CalibratedBinaryDrift.within_budget_iff`
- Dependency: [D5/S3/ConceptDynamics/Experiment/CalibratedBinaryChannel](CalibratedBinaryChannel.md)
- Dependency: [D5/S3/TotalVariation/Pinsker](../../TotalVariation/Pinsker.md)
