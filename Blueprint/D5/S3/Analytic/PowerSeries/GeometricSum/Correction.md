# DeSalvo’s second-order signed bound

## Abstract

DeSalvo’s second-order signed bound.

**Definition 1.1 (Tail threshold condition).**

Lean statement: `D5/S3/Analytic/PowerSeries/GeometricSum/Correction.crossingInequality`

*Formalization.* `D5/S3/Analytic/PowerSeries/GeometricSum/Correction.crossingInequality` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephen DeSalvo (2026). *Stein's method for negative binomial and hyper-negative-binomial laws, with applications*. DOI: [10.48550/arXiv.2611.00275](https://doi.org/10.48550/arXiv.2611.00275). URL: <https://arxiv.org/abs/2611.00275v1>.

*Commentary.*

For a count n the condition is n >= 2 and c(c+1)w^2 <= n(n-1)(1-w)^2.

**Definition 1.2 (First count satisfying the threshold).**

Lean statement: `D5/S3/Analytic/PowerSeries/GeometricSum/Correction.crossing`

*Formalization.* `D5/S3/Analytic/PowerSeries/GeometricSum/Correction.crossing` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephen DeSalvo (2026). *Stein's method for negative binomial and hyper-negative-binomial laws, with applications*. DOI: [10.48550/arXiv.2611.00275](https://doi.org/10.48550/arXiv.2611.00275). URL: <https://arxiv.org/abs/2611.00275v1>.

*Commentary.*

For real w < 1, the natural minimum satisfying the threshold exists. The ratio and sign calculations use c >= 1 and 0 < w < 1.

**Definition 1.3 (Tail mass).**

Lean statement: `D5/S3/Analytic/PowerSeries/GeometricSum/Correction.tailMass`

*Formalization.* `D5/S3/Analytic/PowerSeries/GeometricSum/Correction.tailMass` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephen DeSalvo (2026). *Stein's method for negative binomial and hyper-negative-binomial laws, with applications*. DOI: [10.48550/arXiv.2611.00275](https://doi.org/10.48550/arXiv.2611.00275). URL: <https://arxiv.org/abs/2611.00275v1>.

*Commentary.*

At a natural cutoff m, sum the coefficients at all counts n+m with n natural.

**Definition 1.4 (Ordinary-distance coefficient).**

Lean statement: `D5/S3/Analytic/PowerSeries/GeometricSum/Correction.leadingCoefficient`

*Formalization.* `D5/S3/Analytic/PowerSeries/GeometricSum/Correction.leadingCoefficient` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephen DeSalvo (2026). *Stein's method for negative binomial and hyper-negative-binomial laws, with applications*. DOI: [10.48550/arXiv.2611.00275](https://doi.org/10.48550/arXiv.2611.00275). URL: <https://arxiv.org/abs/2611.00275v1>.

*Commentary.*

Subtract the tail mass of P from the tail mass of T at the first threshold and divide by 2(1-w)^2. The ratio T_n/P_n is n(n-1)(1-w)^2/(c(c+1)w^2) on the source parameter domain. A tie contributes zero to the signed difference.

**Theorem 1.5 (Positive coefficient and quantitative ordinary-distance error).**

Lean statement: `D5/S3/Analytic/PowerSeries/GeometricSum/Correction.leading_error`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/PowerSeries/GeometricSum/Correction.leading_error` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephen DeSalvo (2026). *Stein's method for negative binomial and hyper-negative-binomial laws, with applications*. DOI: [10.48550/arXiv.2611.00275](https://doi.org/10.48550/arXiv.2611.00275). URL: <https://arxiv.org/abs/2611.00275v1>.

*Commentary.*

For c >= 1 and continuation probabilities strictly between zero and one, their arithmetic mean is positive and the leading coefficient is positive. The absolute error of the ordinary total variation after subtracting S_2 times the leading coefficient is at most the cubic and quartic remainder.

**Definition 1.6 (Maximum absolute deviation).**

Lean statement: `D5/S3/Analytic/PowerSeries/GeometricSum/Correction.maxDeviation`

*Formalization.* `D5/S3/Analytic/PowerSeries/GeometricSum/Correction.maxDeviation` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephen DeSalvo (2026). *Stein's method for negative binomial and hyper-negative-binomial laws, with applications*. DOI: [10.48550/arXiv.2611.00275](https://doi.org/10.48550/arXiv.2611.00275). URL: <https://arxiv.org/abs/2611.00275v1>.

*Commentary.*

For a nonempty parameter family, take the maximum of abs(y_j-w) over Fin c.

**Theorem 1.7 (Leading coefficient along fixed-mean families).**

Lean statement: `D5/S3/Analytic/PowerSeries/GeometricSum/Correction.leading_limit`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/PowerSeries/GeometricSum/Correction.leading_limit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephen DeSalvo (2026). *Stein's method for negative binomial and hyper-negative-binomial laws, with applications*. DOI: [10.48550/arXiv.2611.00275](https://doi.org/10.48550/arXiv.2611.00275). URL: <https://arxiv.org/abs/2611.00275v1>.

*Commentary.*

Fix c >= 2 and w < 1. Along any filter of continuation vectors eventually inside the open interval, with arithmetic mean w and S_2 > 0, convergence of the maximum absolute deviation to zero implies that the ordinary distance divided by S_2 tends to the displayed leading coefficient. The eventual positive coordinates and fixed mean supply pointwise mean positivity.

**Definition 1.8 (Exact registered pointwise claim).**

$$\forall c \in \operatorname{PositiveNat}\left(1\right),\; \forall y \in \operatorname{OpenContinuationVectors}\left(c\right),\; \operatorname{mean}\left(y\right) < 1 \land \left(\operatorname{dTV}\left(\operatorname{countLaw}\left(y\right), \operatorname{NB}\left(c, \operatorname{mean}\left(y\right)\right) + \operatorname{correction}\left(y\right)\right) \le \operatorname{min}\left(\frac{9 \cdot \operatorname{spread}\left(y, 2\right)}{2 \cdot \left(1 - \operatorname{mean}\left(y\right)\right)^{2}}, \operatorname{B}\left(y\right)\right) \land \left(0 < \operatorname{leadingCoefficient}\left(c, \operatorname{mean}\left(y\right)\right) \land \left|\operatorname{dTV}\left(\operatorname{countLaw}\left(y\right), \operatorname{NB}\left(c, \operatorname{mean}\left(y\right)\right)\right) - \operatorname{spread}\left(y, 2\right) \cdot \operatorname{leadingCoefficient}\left(c, \operatorname{mean}\left(y\right)\right)\right| \le \operatorname{B}\left(y\right)\right)\right)$$

*Formalization.* `D5/S3/Analytic/PowerSeries/GeometricSum/Correction.claim` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephen DeSalvo (2026). *Stein's method for negative binomial and hyper-negative-binomial laws, with applications*. DOI: [10.48550/arXiv.2611.00275](https://doi.org/10.48550/arXiv.2611.00275). URL: <https://arxiv.org/abs/2611.00275v1>.

*Commentary.*

For c >= 1 and every continuation vector in the open unit interval, the arithmetic mean is below one, the signed distance satisfies both bounds, and the positive leading coefficient gives the stated ordinary-distance error.

**Theorem 1.9 (Signed correction for DeSalvo’s Open Problem 2).**

$$\forall c \in \operatorname{PositiveNat}\left(1\right),\; \forall y \in \operatorname{OpenContinuationVectors}\left(c\right),\; \operatorname{mean}\left(y\right) < 1 \land \left(\operatorname{dTV}\left(\operatorname{countLaw}\left(y\right), \operatorname{NB}\left(c, \operatorname{mean}\left(y\right)\right) + \operatorname{correction}\left(y\right)\right) \le \operatorname{min}\left(\frac{9 \cdot \operatorname{spread}\left(y, 2\right)}{2 \cdot \left(1 - \operatorname{mean}\left(y\right)\right)^{2}}, \operatorname{B}\left(y\right)\right) \land \left(0 < \operatorname{leadingCoefficient}\left(c, \operatorname{mean}\left(y\right)\right) \land \left|\operatorname{dTV}\left(\operatorname{countLaw}\left(y\right), \operatorname{NB}\left(c, \operatorname{mean}\left(y\right)\right)\right) - \operatorname{spread}\left(y, 2\right) \cdot \operatorname{leadingCoefficient}\left(c, \operatorname{mean}\left(y\right)\right)\right| \le \operatorname{B}\left(y\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/PowerSeries/GeometricSum/Correction.result` (`✓ std3`). ∎

*Resolves.* `Problems/desalvo-2026-geometric-sum-open-problem-2` (proved) by `D5/S3/Analytic/PowerSeries/GeometricSum/Correction.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"desalvo-2026-geometric-sum-open-problem-2","declaration_gid":"D5/S3/Analytic/PowerSeries/GeometricSum/Correction.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Stephen DeSalvo (2026). *Stein's method for negative binomial and hyper-negative-binomial laws, with applications*. DOI: [10.48550/arXiv.2611.00275](https://doi.org/10.48550/arXiv.2611.00275). URL: <https://arxiv.org/abs/2611.00275v1>.

*Commentary.*

The arithmetic continuation probability is the parameter in the published question. The registered signed correction and both bounds apply also to homogeneous vectors and shape one. The leading statement includes the quantitative ordinary-distance error and coefficient positivity. The source notes identify the ordinary bound of Vellaisamy–Upadhye and its exact parameter correspondence.

## References

- Truth anchor: `D5/S3/Analytic/PowerSeries/GeometricSum/Correction.claim`
- Truth anchor: `D5/S3/Analytic/PowerSeries/GeometricSum/Correction.crossing`
- Truth anchor: `D5/S3/Analytic/PowerSeries/GeometricSum/Correction.crossingInequality`
- Truth anchor: `D5/S3/Analytic/PowerSeries/GeometricSum/Correction.leadingCoefficient`
- Truth anchor: `D5/S3/Analytic/PowerSeries/GeometricSum/Correction.leading_error`
- Truth anchor: `D5/S3/Analytic/PowerSeries/GeometricSum/Correction.leading_limit`
- Truth anchor: `D5/S3/Analytic/PowerSeries/GeometricSum/Correction.maxDeviation`
- Truth anchor: `D5/S3/Analytic/PowerSeries/GeometricSum/Correction.result`
- Truth anchor: `D5/S3/Analytic/PowerSeries/GeometricSum/Correction.tailMass`
- Dependency: [D5/S3/Analytic/PowerSeries/GeometricSum/Approximation](Approximation.md)
