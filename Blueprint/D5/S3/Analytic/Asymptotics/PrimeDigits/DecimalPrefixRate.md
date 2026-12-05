# Hyman’s explicit convergence rate for decimal prime prefixes

## Abstract

Hyman asks for the convergence rate for the first two digits of primes in section 6.1, item 4. The strict band is uniform over every positive decimal block length and every inclusive real cutoff from ten to the nineteenth.

**Theorem 1.1 (Uniform inclusive band with the all-primes denominator).**

$$\forall k \in \mathbb{N}, a \in \mathbb{N}, N \in \mathbb{R}, 1\leq k \land q\leq a< 10^{k} \land 10^{19}\leq N \longrightarrow {}1\leq \frac{W}{N}C \land 0< C \land\\{}\left|\frac{\operatorname{prefixCount}\left(a, N\right)}{C}-\operatorname{P}\left(a, s\right)-\frac{\operatorname{M}\left(a, s\right)}{W}\right|< \frac{12}{W^{2}} \land \left|\frac{\operatorname{prefixCount}\left(a, N\right)}{C}-\operatorname{P}\left(a, s\right)-\frac{\phi\left(a, s\right)}{K}\right|< \frac{15}{(K \operatorname{log}\left(10\right))^{2}}< \frac{3}{K^{2}}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixRate.strict_prefix_band` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* James M. Hyman (2026). *Leading Digits of Primes: Closed Forms to All Orders, Divergence and the Riemann Hypothesis*. DOI: [10.48550/arXiv.2612.00674](https://doi.org/10.48550/arXiv.2612.00674). URL: <https://arxiv.org/pdf/2612.00674v1>.

*Commentary.*

The frozen theorem riemannHypothesis in D5.S3.Zeros.GRH supplies the hypothesis of the Schoenfeld estimate for Chebyshev psi. The resulting estimate supplies Hyman.primeApprox at strict cell endpoints and Hyman.primeApprox_le for the inclusive denominator. With q = 10^(k - 1), K = floor(log base ten of N) and s = N/10^K, the ratio equals the prefix mass at s plus the centered moment divided by K log(10), with strict error below 15/(K log(10))^2. In the displayed formula C is the inclusive all-primes count, W is log(N), and M is the centered first moment. The symbols P and Phi denote the mass and M/log(10). That bound is strictly below 3/K^2. The numerator counts only primes with at least as many digits as the block.

**Theorem 1.2 (Uniform inclusive band with the two-digit denominator).**

$$\forall k \in \mathbb{N}, a \in \mathbb{N}, N \in \mathbb{R}, 1\leq k \land q\leq a< 10^{k} \land 10^{19}\leq N \longrightarrow C= \operatorname{primeCount}\left(N\right)-4 \land 1\leq \frac{W}{N}C \land 0< C \land\\{}\left|\frac{\operatorname{prefixCount}\left(a, N\right)}{C}-\operatorname{P}\left(a, s\right)-\frac{\operatorname{M}\left(a, s\right)}{W}\right|< \frac{12}{W^{2}} \land \left|\frac{\operatorname{prefixCount}\left(a, N\right)}{C}-\operatorname{P}\left(a, s\right)-\frac{\phi\left(a, s\right)}{K}\right|< \frac{15}{(K \operatorname{log}\left(10\right))^{2}}< \frac{3}{K^{2}}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixRate.strict_two_digit_band` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* James M. Hyman (2026). *Leading Digits of Primes: Closed Forms to All Orders, Divergence and the Riemann Hypothesis*. DOI: [10.48550/arXiv.2612.00674](https://doi.org/10.48550/arXiv.2612.00674). URL: <https://arxiv.org/pdf/2612.00674v1>.

*Commentary.*

For every positive block length the same expansion and strict bounds hold when the denominator counts primes with at least two digits. The denominator equals the inclusive all-primes count minus four. The numerator keeps all primes matching the block, including one-digit primes when the block has length one. In the formula C is the count restricted to primes with at least two digits, and pi(N) is the inclusive all-primes count.

**Theorem 1.3 (The signed coefficient at a decade boundary).**

Lean statement: `D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixRate.coefficient_one`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixRate.coefficient_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* James M. Hyman (2026). *Leading Digits of Primes: Closed Forms to All Orders, Divergence and the Riemann Hypothesis*. DOI: [10.48550/arXiv.2612.00674](https://doi.org/10.48550/arXiv.2612.00674). URL: <https://arxiv.org/pdf/2612.00674v1>.

*Commentary.*

The mass at significand one is 1/(9q). For a two-digit block this is 1/90. The explicit coefficient is obtained by setting the clipped cell width to zero and expanding the logarithms of the rescaled cell endpoints.

**Theorem 1.4 (The coefficient never vanishes).**

Lean statement: `D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixRate.coefficient_one_ne_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixRate.coefficient_one_ne_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* James M. Hyman (2026). *Leading Digits of Primes: Closed Forms to All Orders, Divergence and the Riemann Hypothesis*. DOI: [10.48550/arXiv.2612.00674](https://doi.org/10.48550/arXiv.2612.00674). URL: <https://arxiv.org/pdf/2612.00674v1>.

*Commentary.*

A zero coefficient would give (a + 1)^(9(a + 1)) = 10^(9k + 1) a^(9a). The exponent of 2 in the left side is zero modulo nine and the exponent in the right side is one modulo nine.

**Theorem 1.5 (Signed convergence at powers of ten).**

Lean statement: `D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixRate.signed_decade_limit`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixRate.signed_decade_limit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* James M. Hyman (2026). *Leading Digits of Primes: Closed Forms to All Orders, Divergence and the Riemann Hypothesis*. DOI: [10.48550/arXiv.2612.00674](https://doi.org/10.48550/arXiv.2612.00674). URL: <https://arxiv.org/pdf/2612.00674v1>.

*Commentary.*

At a power of ten the significand is exactly one. Multiplying the uniform band by the decade index makes its remainder tend to zero and gives the signed first-order limit.

## References

- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixRate.coefficient_one`
- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixRate.coefficient_one_ne_zero`
- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixRate.signed_decade_limit`
- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixRate.strict_prefix_band`
- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixRate.strict_two_digit_band`
- Dependency: [D5/S3/Analytic/Asymptotics/PrimeDigits/ConditionalBand](ConditionalBand.md)
- Dependency: [D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixMoments](DecimalPrefixMoments.md)
- Dependency: [D5/S3/Analytic/Asymptotics/PrimeDigits/IntegralExpansion](IntegralExpansion.md)
- Dependency: [D5/S3/Weil/Mertens/Cryptids/Schoenfeld](../../../Weil/Mertens/Cryptids/Schoenfeld.md)
- Dependency: [D5/S3/Zeros/GRH](../../../Zeros/GRH.md)
