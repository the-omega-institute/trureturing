# Hyman's explicit two-scale band

## Abstract

The cutoff N is real and both prime counts include a prime at N. The decade is K(N) = floor(log base ten of N) and the significand is eta(N) = N/10^K(N).

**Theorem 1.1 (Hyman's explicit two-scale band).**

$$\forall N \in \mathbb{R}, \forall d \in \mathbb{N}, 10^{19} \leq N \land 1 \leq d \land d \leq 9 \longrightarrow (\left|\frac{\operatorname{primeLeading}\left(d, N\right)}{\operatorname{Nat.cast}\left(\operatorname{Nat.primeCounting}\left(\lfloor N\rfloor_{\mathbb{N}}\right)\right)} - P\left(d, \operatorname{eta}\left(N\right)\right) - \frac{\phi\left(d, \operatorname{eta}\left(N\right)\right)}{K\left(N\right)}\right| < \frac{15}{(K\left(N\right) \cdot \log\left(10\right))^{2}}) \land (\left|\frac{\operatorname{primeLeading}\left(d, N\right)}{\operatorname{Nat.cast}\left(\operatorname{Nat.primeCounting}\left(\lfloor N\rfloor_{\mathbb{N}}\right)\right)} - P\left(d, \operatorname{eta}\left(N\right)\right) - \frac{\phi\left(d, \operatorname{eta}\left(N\right)\right)}{K\left(N\right)}\right| < \frac{3}{K\left(N\right)^{2}})$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/PrimeDigits/CertifiedBand.strict_band` (`✓ std3`). ∎

*Resolves.* `Problems/hyman-2026-explicit-two-scale-band` (proved) by `D5/S3/Analytic/Asymptotics/PrimeDigits/CertifiedBand.strict_band`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"hyman-2026-explicit-two-scale-band","declaration_gid":"D5/S3/Analytic/Asymptotics/PrimeDigits/CertifiedBand.strict_band","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* James M. Hyman (2026). *Leading Digits of Primes: Closed Forms to All Orders, Divergence and the Riemann Hypothesis*. DOI: [10.48550/arXiv.2612.00674](https://doi.org/10.48550/arXiv.2612.00674). URL: <https://arxiv.org/pdf/2612.00674v1>.

*Commentary.*

The cutoff N is real and both prime counts include a prime at N. The decade is K(N) = floor(log base ten of N) and the significand is eta(N) = N/10^K(N).

With m = floor(eta) and f = eta - m, put g = 1(d < m) + f 1(d = m), D = 1/9 + g, A = (d+1) log(d+1) - d log(d), B = eta log(eta) - m log(m), and c = (10/9 - A/log(10))/9. Then E = 1/9 + c log(10) + (1-A) 1(d < m) + (f-B) 1(d = m). The coefficients are P = (1+9g)/(9 eta) and Phi = (P/log(10)) (E/D - (1-log(eta))).

The frozen riemannHypothesis theorem supplies the hypothesis of the repository's Schoenfeld estimate. The resulting pointwise bound on Chebyshev psi gives the logarithmic-scale error bound. The comparison log(10) > 2.3 gives the strict band with constant 3.

## References

- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/CertifiedBand.strict_band`
- Dependency: [D5/S3/Analytic/Asymptotics/PrimeDigits/ConditionalBand](ConditionalBand.md)
- Dependency: [D5/S3/Weil/Mertens/Cryptids/Schoenfeld](../../../Weil/Mertens/Cryptids/Schoenfeld.md)
- Dependency: [D5/S3/Zeros/GRH](../../../Zeros/GRH.md)
