# Prescribed survival residuals on separated time intervals

## Abstract

A separated time window gives an exact feasibility test for a prescribed survival residual.

**Theorem 1.1 (Feasibility from the zero threshold and the upper tail).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/SeparatedSurvivalResidual.admissible_iff_cutoff_tests`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/SeparatedSurvivalResidual.admissible_iff_cutoff_tests` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a positive cutoff c. The correcting measure P is carried by (0,c] and the residual measure Q is carried by [c,∞). The residual R is the survival integral of an integrable signed profile under Q. The correcting profile must have zero signed mass, satisfy the cap and the two part budgets, and keep the absolute residual plus correction within the prescribed tolerance for every nonnegative threshold. The part budgets are nonnegative.`D5/S3/Geometry/ProbabilityTransport/PrescribedSurvivalResidual`

Every feasible profile leaves R(0) and all values R(t) for t ≥ c unchanged. At zero the kernel is one and the signed mass vanishes. At or above c the kernel vanishes throughout the correcting support. Conversely R is affine on [0,c], including its right endpoint. Its magnitude there is bounded by the larger endpoint magnitude. The zero correction therefore achieves the tolerance whenever the tests at zero and on [c,∞) hold. Both support conditions allow an atom at c.

Taking the tolerance to be ε − δ gives an exact margin test for each marginal whose correcting support lies below the same cutoff. This applies to a residual assigned to the complementary time interval.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/SeparatedSurvivalResidual.admissible_iff_cutoff_tests`
- Dependency: [D5/S3/Geometry/ProbabilityTransport/PrescribedSurvivalResidual](PrescribedSurvivalResidual.md)
- Narrative reference: [D5/S3/Geometry/ProbabilityTransport/PrescribedSurvivalResidual](PrescribedSurvivalResidual.md)
