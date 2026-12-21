# Moment differences and the one-sided slopes

## Abstract

The cutoff moment endpoints determine the ordinary one-sided derivatives of the fixed-slope optimum.

**Theorem 1.1 (All first-moment differences at an attaining pair).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/Derivatives.qualifying_cutoff_defect_interval`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/Derivatives.qualifying_cutoff_defect_interval` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a slope for a continuous readout on a nonempty compact real carrier and a finite cap carried by it. A qualifying cutoff brackets the prescribed common mass with its strict and closed tail masses. At zero cutoff use the smaller of the budget and total cap mass. The attainable differences are the closed interval from the least addition moment minus the greatest removal moment to the greatest addition moment minus the least removal moment. Common padding retains the moment difference and the corrected payoff of any slack attainer at zero cutoff.

**Theorem 1.2 (The ordinary left and right derivatives).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/Derivatives.qualifying_cutoff_derivatives`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/Derivatives.qualifying_cutoff_derivatives` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With the same compact carrier, readout, cap, budget and qualifying cutoff, the fixed-slope maximum is the envelope of affine payoffs indexed by the compact feasible moment and readout image. The ordinary left derivative is the least removal moment minus the greatest addition moment. The ordinary right derivative is the greatest removal moment minus the least addition moment. Both derivatives are zero at zero mass.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/Derivatives.qualifying_cutoff_defect_interval`
- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/Derivatives.qualifying_cutoff_derivatives`
- Dependency: [D5/S3/Analytic/Convexity/Danskin](../../../Analytic/Convexity/Danskin.md)
- Dependency: [D5/S3/Geometry/ProbabilityTransport/JointCappedZeroMoments](../JointCappedZeroMoments.md)
