# Optimal affine slopes at a full two-atom cap

## Abstract

The full two-atom cap fixes the mean at which a minimizing affine slope supports the readout.

**Theorem 1.1 (Attainment at a fixed slope).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/JointCappedFullCapSlope.full_cap_fixed_slope_max`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/JointCappedFullCapSlope.full_cap_fixed_slope_max` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On the unit interval with continuous readout and positive endpoint capacities, assume the common mass limit covers the sum of the capacities. At any fixed slope, the payoff attains its maximum. The full cap is the removal and the addition is concentrated at a maximizer of the corrected readout.

**Theorem 1.2 (Supporting slopes characterize all minimizers).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/JointCappedFullCapSlope.full_cap_minimizer_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/JointCappedFullCapSlope.full_cap_minimizer_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For continuous concave readout under the full-cap budget, the equal-moment maximum is attained by removing the cap and adding at its mean. An affine slope minimizes the fixed-slope maximum exactly when its corrected readout attains its maximum at the same mean.

**Theorem 1.3 (Exact square-root optimum and minimizing slope).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/JointCappedFullCapSlope.sqrt_full_cap_optimum`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/JointCappedFullCapSlope.sqrt_full_cap_optimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the square-root readout and positive left and right capacities A and E, assume the budget can use both capacities. The unique minimizing slope is half the square root of the ratio of total capacity to right capacity. The value is the square root of the product of right and total capacity, less the right capacity.

**Theorem 1.4 (A square-root attaining pair).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/JointCappedFullCapSlope.sqrt_full_cap_attaining_pair`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/JointCappedFullCapSlope.sqrt_full_cap_attaining_pair` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the same full-cap conditions, remove the entire cap and add the same mass at the ratio of right to total capacity. The pair has equal moments and attains both the constrained value and the corrected payoff at the unique minimizing slope.

**Theorem 1.5 (Normalized limits as the right capacity vanishes).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/JointCappedFullCapSlope.sqrt_full_cap_attained_limits`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/JointCappedFullCapSlope.sqrt_full_cap_attained_limits` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a positive left capacity. As right capacity decreases to zero, assume the common budget eventually covers the full cap and the chosen slopes eventually minimize the objective. The slope multiplied by the square root of right capacity tends to half the square root of left capacity. The attained value divided by the square root of right capacity tends to the square root of left capacity.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/JointCappedFullCapSlope.full_cap_fixed_slope_max`
- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/JointCappedFullCapSlope.full_cap_minimizer_iff`
- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/JointCappedFullCapSlope.sqrt_full_cap_attained_limits`
- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/JointCappedFullCapSlope.sqrt_full_cap_attaining_pair`
- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/JointCappedFullCapSlope.sqrt_full_cap_optimum`
- Dependency: [D5/S3/Geometry/ProbabilityTransport/JointCappedTwoAtom](JointCappedTwoAtom.md)
