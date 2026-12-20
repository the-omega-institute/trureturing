# A Fejer majorant for the mean square

## Abstract

A length-weighted Dirichlet mean-square bound

**Theorem 1.1 (Length-weighted coefficient energy).**

Lean statement: `D5/S3/Analytic/Asymptotics/DirichletLengthMeanSquare.length_weighted_mean_square`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/DirichletLengthMeanSquare.length_weighted_mean_square` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take a natural cutoff N, complex coefficients a(n) and a real height T ≥ 2. For P(t) = Σ a(n) exp(−it log n), with 1 ≤ n ≤ N, the integral of |P(t)|² from zero to T is bounded by 32π times the sum of (T + n)|a(n)|² on the same cutoff.

With b = 1/T, the Fejer kernel is at least b/(8π) on the integration window. Its triangular Fourier transform eliminates pairs whose logarithmic frequencies differ by more than b. For a fixed n, any contributing positive integer m satisfies |m − n| ≤ 2bn, so the row has at most 1 + 4bn entries. Pair symmetry and the inequality 2|a(m)a(n)| ≤ |a(m)|² + |a(n)|² give the stated coefficient weight.

Applying the bound to the full weighted von Mangoldt series requires passage from finite cutoffs and a separate estimate of its weighted coefficients.`D5/S3/Analytic/Asymptotics/DirichletPolynomialMeanSquare``D5/S3/Analytic/Fourier/AngularFejerKernel`

## References

- Truth anchor: `D5/S3/Analytic/Asymptotics/DirichletLengthMeanSquare.length_weighted_mean_square`
- Dependency: [D5/S3/Analytic/Asymptotics/DirichletPolynomialMeanSquare](DirichletPolynomialMeanSquare.md)
- Dependency: [D5/S3/Analytic/Fourier/AngularFejerKernel](../Fourier/AngularFejerKernel.md)
- Narrative reference: [D5/S3/Analytic/Asymptotics/DirichletPolynomialMeanSquare](DirichletPolynomialMeanSquare.md)
- Narrative reference: [D5/S3/Analytic/Fourier/AngularFejerKernel](../Fourier/AngularFejerKernel.md)
