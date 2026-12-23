# Nonzero symmetric physical scale residual and its distinct-root bound

## Abstract

Nonzero symmetric physical scale residual and its distinct-root bound.

**Theorem 1.1 (The symmetric residual cannot be identically zero).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/SymmetricBernstein.symmetric_residual_not_identically_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/SymmetricBernstein.symmetric_residual_not_identically_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For fixed nonzero signal g over the stated ordered field, the physical assumptions are 1/4 < Q < U < 1 and P = Q + 1 − U. The normalization x = (4Q − 1)/3 and y = (U − Q)/(1 − Q) maps this strict overlap triangle into the open unit square, where y and 1 − x are nonzero for cancellation.

Vanishing at every field element k would force two cleared coefficient expressions to vanish. An exact rational Bernstein expansion of bidegree (9, 8) certifies strict positivity of a bilinear combination of the two normalized polynomials on the entire closed unit square, including its edges and corners. The normalized polynomials therefore cannot vanish together on the closed square.

Wenlin Zhang (AlyciaBHZ) supplied the symmetric nonvanishing theorem and its exact Bernstein certificate. [Original submission #41789](https://github.com/the-omega-institute/trureturing/pull/41789) · [Original registration](https://github.com/the-omega-institute/trureturing/issues/39256#issuecomment-7516511008) · [Authored source](https://github.com/the-omega-institute/trureturing/commit/60d7720e2f598a95e6b4b3be22251f646d502de6)

**Theorem 1.2 (The actual symmetric physical residual has at most two distinct compatible scales).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/SymmetricBernstein.symmetric_physical_atMostTwo`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/SymmetricBernstein.symmetric_physical_atMostTwo` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two lanes use the shared literal squared-overlap deficit of DoubleSwapScale. The undivided symmetric residual is a quadratic in the common inverse intensity scale. The existing three-root theorem and the symmetric Bernstein nonvanishing proof show that any three roots coincide in at least one pair under the given overlap and fixed nonzero signal conditions.

These conclusions concern the scalar residual for fixed data. Existence of a positive twist or scale, physical geometric realization, oriented source matching, stationarity, varying error, and the general RT problem remain open here.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/SymmetricBernstein.symmetric_physical_atMostTwo`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/SymmetricBernstein.symmetric_residual_not_identically_zero`
- Dependency: [D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapScale](DoubleSwapScale.md)
