# The support bound gives the sample count

## Abstract

Exact sample counts for bounded Nyman multiplicities

**Theorem 1.1 (One endpoint and distinct positive samples).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredMultiplicitySamples.anchored_samples_identify`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredMultiplicitySamples.anchored_samples_identify` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose the possible multiplicities are 1 through M. The finite deficit profile is a polynomial in the depth, vanishes at zero, and has degree at most M. Each positive power of the depth passes through the full-line integral with a positive factor. The constant term of the profile divided by depth after integration is π times the first moment, which the coefficient at zero gives.

Each positive sample recovers the normalized deficit value at its depth. On [0, 1], the depth is strictly increasing, including at the right endpoint. The sample at zero and M − 1 distinct positive depths give M values of a polynomial of degree at most M − 1. Equality at these values implies equality of polynomials. The positive integral factors preserve the individual profile coefficients. Substituting one minus the variable gives the original weights as the negatives of the positive-degree coefficients. At M = 1 the sample at zero suffices.

**Theorem 1.2 (Fewer samples leave a collision).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredMultiplicitySamples.fewer_samples_collision`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredMultiplicitySamples.fewer_samples_collision` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At finite support the exact coefficient is linear in the M real weights. If the number of scalar samples is less than M, this linear map has a nonzero kernel element. Its coordinatewise positive and negative parts give distinct nonnegative weight sequences whose coefficient values agree at every sampled parameter.

This gives a lower bound for exact samples with a known support bound and unconstrained total mass. The matching upper bound uses the sample at zero. Quantitative bounds for inversion under observation error require estimates for the chosen sample locations.

**Theorem 1.3 (Consecutive Cauchy moments).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredMultiplicitySamples.moment_succ_recurrence`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredMultiplicitySamples.moment_succ_recurrence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every integer j at least one, let I(j) be the integral of (1 + u²)⁻ʲ over the real line. The identity 2j I(j + 1) = (2j − 1) I(j) determines all such moments from I(1) = π.

The derivative of u(1 + u²)⁻ʲ is the difference of the two integrands with their stated coefficients. The primitive tends to zero at either end of the real line. The full-line fundamental theorem of calculus gives the recurrence.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredMultiplicitySamples.anchored_samples_identify`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredMultiplicitySamples.fewer_samples_collision`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredMultiplicitySamples.moment_succ_recurrence`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/MultiplicityInversion](MultiplicityInversion.md)
