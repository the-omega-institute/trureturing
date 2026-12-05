# The simplex integral for the finite-gap mass

## Abstract

The exact defect mass for arbitrary real gaps

**Theorem 1.1 (The confluent simplex formula).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanSimplexGapMass.mass_eq_simplex_integral`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanSimplexGapMass.mass_eq_simplex_integral` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Carl de Boor (2005). *Divided Differences*. URL: <https://arxiv.org/abs/math/0502036>.

*Commentary.*

For n + 1 real gaps p, integrate the n-th derivative of the clamped power with exponent n + 1/2 at the barycentric average of the squared gaps. The simplex uses coordinate volume of total mass 1/n!. The derivative equals 2Γ(n + 3/2)/√π times the square root of the nonnegative argument, including at zero.

The rational product is the Laplace transform of a weighted sum of independent rate-one exponentials. The half-line integral of the Laplace deficit gives its square-root moment. Radial factorization separates the Gamma moment from the simplex average. The cancellation of the factorial in these two factors gives the stated volume convention.

The formula applies to the zero-depth mass for any fixed finite family. Coincident squared gaps and any number of zero gaps are allowed.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanSimplexGapMass.mass_eq_simplex_integral`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanQuantitativeGapError](NymanQuantitativeGapError.md)
- Dependency: [D5/S3/Quantum/Measurement/ConditionalSubentropyGuessingBound](../../Quantum/Measurement/ConditionalSubentropyGuessingBound.md)
