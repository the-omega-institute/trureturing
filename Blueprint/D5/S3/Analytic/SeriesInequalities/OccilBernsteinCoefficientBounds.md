# Sharp Bernstein Approximation Bounds

## Abstract

Binomial and hypergeometric variances give sharp pointwise and degree-elevated Bernstein coefficient bounds.

**Theorem 1.1 (Uniform approximation and quadratic equality).**

Lean statement: `D5/S3/Analytic/SeriesInequalities/OccilBernsteinCoefficientBounds.uniform_bounds`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/SeriesInequalities/OccilBernsteinCoefficientBounds.uniform_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Peter Occil (2026). *Open Questions on the Bernoulli Factory Problem*. URL: <https://peteroupc.github.io/bernreq.html#Other_Questions>.

*Commentary.*

Let n be a positive integer and M a nonnegative real. On the closed unit interval, let f be convex and have a within-interval derivative f′ with Lipschitz constant M. The usual Bernstein sample polynomial B(n,f) satisfies 0 ≤ B(n,f)(x) − f(x) ≤ M x(1−x)/(2n) at every x in [0,1]. The derivative bound makes Mx²/2 − f(x) convex. Apply finite Jensen to it and to f using the normalized binomial weights, whose sampled mean is x and variance is x(1−x)/n. For c ≥ M/8, the corrected polynomial satisfies 0 ≤ f(x) − (B(n,f)(x) − c/n) ≤ c/n. For every a,b, the quadratic Mx²/2 + ax + b attains the pointwise upper bound, including the endpoint values x = 0 and x = 1.

**Theorem 1.2 (Bernstein coefficients of the polynomial difference).**

Lean statement: `D5/S3/Analytic/SeriesInequalities/OccilBernsteinCoefficientBounds.coefficient_defect_realization`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/SeriesInequalities/OccilBernsteinCoefficientBounds.coefficient_defect_realization` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Peter Occil (2026). *Open Questions on the Bernoulli Factory Problem*. URL: <https://peteroupc.github.io/bernreq.html#Other_Questions>.

*Commentary.*

For natural numbers n and d and any real-valued function f on the reals, put m = n+d. In the normalized degree-m Bernstein basis, B(n,f) − B(m,f) is the realization of the coefficient array A(k) = elevate(n,d,i ↦ f(i/n),k) − f(k/m) for 0 ≤ k ≤ m. Degree elevation expresses the first polynomial in this basis and subtraction removes the degree-m sample at k/m. The identity uses Lean's totalized real division at zero degree.

**Theorem 1.3 (Sharp bounds for the elevated coefficient defect).**

Lean statement: `D5/S3/Analytic/SeriesInequalities/OccilBernsteinCoefficientBounds.coefficient_defect_bounds`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/SeriesInequalities/OccilBernsteinCoefficientBounds.coefficient_defect_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Peter Occil (2026). *Open Questions on the Bernoulli Factory Problem*. URL: <https://peteroupc.github.io/bernreq.html#Other_Questions>.

*Commentary.*

Let n and d be natural numbers with n > 0, m = n+d ≥ 2, and 0 ≤ k ≤ m. On [0,1], let f be convex and have a within-interval derivative f′ that is Lipschitz with nonnegative constant M. Then A(k) lies between zero and M/2 times (1/n − 1/m) k(m−k)/(m(m−1)). The normalized hypergeometric weights have mass one. Their first falling-factorial moment gives mean k/m for i/n. Combining it with the second falling-factorial moment gives the variance (1/n − 1/m) k(m−k)/(m(m−1)). Finite Jensen for f and for t ↦ Mt²/2 − f(t) gives the lower and upper bounds.

**Theorem 1.4 (Quadratic equality at every elevated index).**

Lean statement: `D5/S3/Analytic/SeriesInequalities/OccilBernsteinCoefficientBounds.quadratic_coefficient_defect`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/SeriesInequalities/OccilBernsteinCoefficientBounds.quadratic_coefficient_defect` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Peter Occil (2026). *Open Questions on the Bernoulli Factory Problem*. URL: <https://peteroupc.github.io/bernreq.html#Other_Questions>.

*Commentary.*

For n > 0, m = n+d ≥ 2, and 0 ≤ k ≤ m, take q(t) = Mt²/2 + at + b with M ≥ 0 and real a,b. Its elevated coefficient defect equals M/2 times (1/n − 1/m) k(m−k)/(m(m−1)). The mass and first moment cancel the affine terms, and the quadratic term contributes exactly half the curvature times the variance. These quadratics are convex with M-Lipschitz derivative on [0,1], so they attain the upper bound at each index.

**Theorem 1.5 (The least uniform correction constant).**

Lean statement: `D5/S3/Analytic/SeriesInequalities/OccilBernsteinCoefficientBounds.sharp_correction_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/SeriesInequalities/OccilBernsteinCoefficientBounds.sharp_correction_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Peter Occil (2026). *Open Questions on the Bernoulli Factory Problem*. URL: <https://peteroupc.github.io/bernreq.html#Other_Questions>.

*Commentary.*

For positive integers n < m and nonnegative M, the degree-m Bernstein coefficients of (B(m,f) − c/m) − (B(n,f) − c/n) are nonnegative for every convex f with an M-Lipschitz derivative on [0,1] exactly when c is at least M floor(m²/4)/(2m(m−1)). The product k(m−k) attains its maximum floor(m²/4) at k = floor(m/2). A curvature-M quadratic attains the upper defect bound there.

**Theorem 1.6 (A uniform upper bound for doublings).**

Lean statement: `D5/S3/Analytic/SeriesInequalities/OccilBernsteinCoefficientBounds.doubling_sharpCorrectionConstant_le`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/SeriesInequalities/OccilBernsteinCoefficientBounds.doubling_sharpCorrectionConstant_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Peter Occil (2026). *Open Questions on the Bernoulli Factory Problem*. URL: <https://peteroupc.github.io/bernreq.html#Other_Questions>.

*Commentary.*

For every integer n ≥ 2, the sharp constant at degree 2n is Mn/(4(2n−1)), which is at most M/6. The bound supplies coefficientwise nonnegative corrected increments for every such doubling.

## References

- Truth anchor: `D5/S3/Analytic/SeriesInequalities/OccilBernsteinCoefficientBounds.coefficient_defect_bounds`
- Truth anchor: `D5/S3/Analytic/SeriesInequalities/OccilBernsteinCoefficientBounds.coefficient_defect_realization`
- Truth anchor: `D5/S3/Analytic/SeriesInequalities/OccilBernsteinCoefficientBounds.doubling_sharpCorrectionConstant_le`
- Truth anchor: `D5/S3/Analytic/SeriesInequalities/OccilBernsteinCoefficientBounds.quadratic_coefficient_defect`
- Truth anchor: `D5/S3/Analytic/SeriesInequalities/OccilBernsteinCoefficientBounds.sharp_correction_iff`
- Truth anchor: `D5/S3/Analytic/SeriesInequalities/OccilBernsteinCoefficientBounds.uniform_bounds`
- Dependency: [D5/S3/Analytic/SeriesInequalities/OccilBernsteinDegreeElevation](OccilBernsteinDegreeElevation.md)
