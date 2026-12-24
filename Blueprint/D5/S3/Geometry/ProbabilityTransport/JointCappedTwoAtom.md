# Exact capped transport with two endpoint atoms

## Abstract

Common padding and Jensen's inequality give the exact capped value for two endpoint atoms.

**Theorem 1.1 (Padding up to a prescribed common mass).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/JointCappedTwoAtom.exists_common_padding`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/JointCappedTwoAtom.exists_common_padding` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let the real carrier be compact, the readout continuous there, and the finite cap supported there. A target mass between the original common mass and both the budget and cap mass can be reached by adding the same submeasure of the unused cap to each side. Feasibility, the moment defect and the readout difference are preserved.

**Theorem 1.2 (Value at a maximizing feasible mean).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/JointCappedTwoAtom.exact_max_at_mean`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/JointCappedTwoAtom.exact_max_at_mean` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On the unit interval with continuous concave readout, nonnegative endpoint capacities and positive saturated mass, maximize the gap above the endpoint chord on the interval of means permitted by those capacities. The exact constrained value is the gap at that mean times the saturated mass. Endpoint removal and Dirac addition at that mean attain it. Common padding handles smaller masses, and Jensen's inequality bounds addition at any fixed mean.

**Theorem 1.3 (Existence of an attaining mean and measure pair).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/JointCappedTwoAtom.exists_exact_max`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/JointCappedTwoAtom.exists_exact_max` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With the same hypotheses and positive saturated mass, the feasible mean interval is nonempty and compact. The continuous chord gap attains its maximum there, and the indicated Dirac addition and endpoint removal have equal first moments and the required common mass.

**Theorem 1.4 (Zero saturated mass).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/JointCappedTwoAtom.exact_max_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/JointCappedTwoAtom.exact_max_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For nonnegative capacities and budget, if the smaller of the budget and total capacity is zero, the equal-moment maximum is zero. The zero pair attains it for every real readout on the carrier.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/JointCappedTwoAtom.exact_max_at_mean`
- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/JointCappedTwoAtom.exact_max_zero`
- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/JointCappedTwoAtom.exists_common_padding`
- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/JointCappedTwoAtom.exists_exact_max`
- Dependency: [D5/S3/Geometry/ProbabilityTransport/JointCappedMeasureCutoff](JointCappedMeasureCutoff.md)
