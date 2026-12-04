# The band from the explicit Chebyshev estimate

## Abstract

PsiEstimate is the bound |psi(x) - x| <= (7/8) sqrt(x) (log x)^2 for every real x at least 5000.

**Theorem 1.1 (The band from the explicit Chebyshev estimate).**

$$\operatorname{PsiEstimate} \longrightarrow \forall N \in \mathbb{R}, \forall d \in \mathbb{N}, 10^{19} \leq N \land 1 \leq d \land d \leq 9 \longrightarrow \left|\frac{\operatorname{primeLeading}\left(d, N\right)}{\operatorname{Nat.cast}\left(\operatorname{Nat.primeCounting}\left(\lfloor N\rfloor_{\mathbb{N}}\right)\right)} - P\left(d, \operatorname{eta}\left(N\right)\right) - \frac{\phi\left(d, \operatorname{eta}\left(N\right)\right)}{K\left(N\right)}\right| < \frac{15}{(K\left(N\right) \cdot \log\left(10\right))^{2}}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/PrimeDigits/ConditionalBand.strict_band_of_psiEstimate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* James M. Hyman (2026). *Leading Digits of Primes: Closed Forms to All Orders, Divergence and the Riemann Hypothesis*. DOI: [10.48550/arXiv.2612.00674](https://doi.org/10.48550/arXiv.2612.00674). URL: <https://arxiv.org/pdf/2612.00674v1>.

*Commentary.*

PsiEstimate is the bound |psi(x) - x| <= (7/8) sqrt(x) (log x)^2 for every real x at least 5000.

After normalization the two count errors are at most 5/(log N)^2 each. The ratio contributes a strict error less than 12/(log N)^2 and the change from log N to K(N) log(10) contributes at most 3/(K(N) log(10))^2.

## References

- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/ConditionalBand.strict_band_of_psiEstimate`
- Dependency: [D5/S3/Analytic/Asymptotics/PrimeDigits/DigitCounts](DigitCounts.md)
- Dependency: [D5/S3/Analytic/Asymptotics/PrimeDigits/DigitMoments](DigitMoments.md)
- Dependency: [D5/S3/Analytic/Asymptotics/PrimeDigits/IntegralExpansion](IntegralExpansion.md)
