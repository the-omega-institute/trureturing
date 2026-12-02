# Nyman coefficient instability with a higher moment bound

## Abstract

A higher moment bound still permits exponentially close Nyman coefficient curves.

**Theorem 1.1 (Moment-constrained pairs with close coefficient curves).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/MultiplicityMomentInstability.bounded_moment_coefficient_instability`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/MultiplicityMomentInstability.bounded_moment_coefficient_instability` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For n at least two and any natural moment order q, put λ = (2n)⁻ᑫ. Use the common atom of mass 1 − λ at multiplicity one. Put the remaining mass on n + J, with J binomial of degree n and parameter one half, conditioned respectively on even and odd parity. The two laws have unit mass and equal first moments. Because each tail lies from n to 2n, each q-th moment is at most 2 − λ, and the weighted distance is exactly 3nλ. Disjoint parity supports add the two tail first moments, each 3n/2.

At generating parameter z the signed tail polynomial is 2⁽¹⁻ⁿ⁾ zⁿ(1 − z)ⁿ. Setting z = 1 − y leaves a profile difference whose magnitude is at most λ 8⁽¹⁻ⁿ⁾ y because y(1 − y) is at most one quarter. For the full-line observation y = r/(1 + u²) with r in [0, 1]. Both profiles are integrable and the Cauchy kernel integrates to π. The prefactor 1 + k is at most two. The first moments cancel in the difference of the two coefficient curves, whose uniform distance is at most 2πλ 8⁽¹⁻ⁿ⁾.

For fixed q ≥ 2, choosing n proportional to the logarithm of the reciprocal positive error tolerance δ gives a lower inverse modulus of order (log(1/δ))⁽¹⁻ᑫ⁾. The common first moment may depend on n. The weights are abstract probability weights, with an arithmetic realization requiring separate evidence.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/MultiplicityMomentInstability.bounded_moment_coefficient_instability`
- Dependency: [D5/S3/Analytic/PetzDyadicEscapeSpectrum](../PetzDyadicEscapeSpectrum.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/MultiplicityInversion](MultiplicityInversion.md)
