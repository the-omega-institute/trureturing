# Sharp loss under two conserved moments

## Abstract

A three-point interpolation defect determines the loss under two conserved moments.

**Theorem 1.1 (An attaining triple on a finite carrier).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/JointMomentTripleLoss.exact_two_moment_loss`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/JointMomentTripleLoss.exact_two_moment_loss` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a finite set of real times and a real readout F there. The input weights have sum zero, time-weighted sum zero, and sum of absolute values at most a nonnegative budget. The greatest pairing with F is the budget times the largest half interpolation error over all ordered triples, including zero in the maximum.

At each time the admissible affine coefficients form a strip. A three-point fit shifts the line through the outer points by half the middle defect. Helly's theorem gives one fit for the whole finite set. Subtracting the fit leaves the pairing unchanged.

A maximizing triple gives signed weights proportional to the two adjacent spacings and the negative total spacing. They cancel both moments. Scaling by the budget and choosing the sign attains the bound. A zero maximum is attained by the zero weights.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/JointMomentTripleLoss.exact_two_moment_loss`
