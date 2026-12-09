# Sharp Newton error for the cosine fixed point

## Abstract

A weighted integral gives the exact Newton error at the cosine fixed point and the sharp quadratic bounds on the unit interval.

**Theorem 1.1 (The exact error factor decreases strictly on the unit interval).**

Lean statement: `D5/S3/Analytic/PowerSeries/DottieNewton.sharp_newton_error`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/PowerSeries/DottieNewton.sharp_newton_error` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Valerii Salov (2012). *Inevitable Dottie Number. Iterals of cosine and sine*. DOI: [10.48550/arXiv.1212.1027](https://doi.org/10.48550/arXiv.1212.1027). URL: <https://arxiv.org/abs/1212.1027v1>.

*Acknowledgement.* J. M. Ortega (1968). *The Newton-Kantorovich Theorem*. DOI: [10.2307/2313800](https://doi.org/10.2307/2313800). URL: <https://www.jstor.org/stable/2313800>.

*Commentary.*

Let α be the unique real fixed point of cosine, supplied by DottieIteration. For the Newton map N(x) = x − (x − cos x)/(1 + sin x), the denominator is at least one on [0, 1]. The error equals Q(x)(x − α)² there, where Q(x) is the integral of t cos(α + t(x − α)) from t = 0 to 1 divided by 1 + sin x. The identity follows by integrating the derivative of (u − α) sin u + cos u along the segment from α to x.

The integrand depends continuously on x and t. The numerator is positive and strictly decreases with x because cosine decreases on [0, 1] and the weight is positive for t > 0. The positive denominator increases, so Q is continuous and strictly decreasing through α, where Q(α) = α/[2(1 + sin α)].

The greatest uniform lower coefficient is Q(1) = (N(1) − α)/(1 − α)². The least uniform upper coefficient is Q(0) = (1 − α)/α². At a nonfixed seed, the lower bound has equality only at 1 and the upper bound only at 0. On [α, 1] the least upper coefficient is Q(α). Every seed strictly above α has a smaller coefficient, and coefficients along the orbit from 1 approach Q(α).

The exact first image of [0, 1] is [α, 1]. The root stays fixed, 0 maps to 1, and every other nonfixed seed lands strictly between α and 1. Above α, the positive residual makes N(x) < x. Every nonfixed orbit stays strictly above α and decreases strictly from its first iterate onward. The bound Q(x) ≤ 1/2 gives convergence, and continuity gives Q(α) as the limit of the successive quadratic error ratios.

## References

- Truth anchor: `D5/S3/Analytic/PowerSeries/DottieNewton.sharp_newton_error`
- Dependency: [D5/S3/Analytic/PowerSeries/DottieIteration](DottieIteration.md)
