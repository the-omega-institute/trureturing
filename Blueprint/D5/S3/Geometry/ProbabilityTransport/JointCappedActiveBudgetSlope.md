# Optimal affine slopes under a two-atom cap and mass limit

## Abstract

At the saturated mass, the affine correction acts on two independently feasible choices.

**Theorem 1.1 (Minimizing the corrected endpoint chord).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/JointCappedActiveBudgetSlope.endpoint_chord_min_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/JointCappedActiveBudgetSlope.endpoint_chord_min_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On a closed interval of means, a minimum at the lower endpoint allows slopes at most the uncorrected endpoint secant. A minimum at the upper endpoint allows slopes at least the secant. An interior minimum forces equality, and a singleton interval allows every slope.

**Theorem 1.2 (Simultaneous optimality of addition and removal).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/JointCappedActiveBudgetSlope.minimizer_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/JointCappedActiveBudgetSlope.minimizer_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume positive capacities at zero and one, a positive common mass limit and a continuous concave readout on the unit interval. At any maximizing feasible chord-gap mean, an optimal slope maximizes the corrected readout on the carrier and minimizes its endpoint chord on the feasible mean interval. The same two conditions suffice. Saturating the common mass preserves the corrected payoff and allows the addition and removal to be tested independently.

**Theorem 1.3 (Unique square-root slope at the clipped mean).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/JointCappedActiveBudgetSlope.sqrt_optimum`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/JointCappedActiveBudgetSlope.sqrt_optimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the square-root readout, clip one quarter to the feasible mean interval. The unique minimizing slope is the reciprocal of twice the square root of that mean. The attained maximum is the saturated mass times the square root of the clipped mean less that mean.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/JointCappedActiveBudgetSlope.endpoint_chord_min_iff`
- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/JointCappedActiveBudgetSlope.minimizer_iff`
- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/JointCappedActiveBudgetSlope.sqrt_optimum`
- Dependency: [D5/S3/Geometry/ProbabilityTransport/JointCappedFullCapSlope](JointCappedFullCapSlope.md)
