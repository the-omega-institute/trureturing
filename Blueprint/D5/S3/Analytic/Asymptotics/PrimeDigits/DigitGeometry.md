# Decimal decade and significand

## Abstract

K(N) is the natural floor of the base-ten logarithm and equals the integer floor for N at least 1. The significand eta(N) is N divided by 10 to the power K(N).

**Theorem 1.1 (Decimal decade and significand).**

$$\forall N \in \mathbb{R}, 1 \leq N \longrightarrow 1 \leq eta\left(N\right) < 10$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry.η_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* James M. Hyman (2026). *Leading Digits of Primes: Closed Forms to All Orders, Divergence and the Riemann Hypothesis*. DOI: [10.48550/arXiv.2612.00674](https://doi.org/10.48550/arXiv.2612.00674). URL: <https://arxiv.org/pdf/2612.00674v1>.

*Commentary.*

K(N) is the natural floor of the base-ten logarithm and equals the integer floor for N at least 1. The significand eta(N) is N divided by 10 to the power K(N).

The leading-digit weight is the indicator of the union of the half-open intervals from d times 10 to the power j to (d+1) times the same power, for every integer j. Hyman's formulas use m equal to the floor of the significand and f equal to its fractional part. At an integral significand the current partial interval has length zero.

## References

- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry.η_bounds`
