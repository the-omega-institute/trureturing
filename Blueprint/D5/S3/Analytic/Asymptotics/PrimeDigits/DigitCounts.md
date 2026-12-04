# Inclusive prime counts by leading digit

## Abstract

The numerator counts natural primes p with p at most N and with the specified leading digit. The strict cutoff splits into disjoint half-open digit intervals. The possible prime exactly at N contributes at most one.

**Definition 1.1 (Inclusive leading-digit prime count).**

$$\forall d \in \mathbb{N}, \forall N \in \mathbb{R}, \operatorname{primeLeading}\left(d, N\right) = \operatorname{Nat.count}\left((p \mapsto \operatorname{Nat.Prime}\left(p\right) \land p \in \operatorname{digitSet}\left(d\right)), \lfloor N\rfloor_{\mathbb{N}} + 1\right)$$

*Formalization.* `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitCounts.primeLeading` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Nat.count runs over natural p below the stated limit. The membership test casts p to the reals, and the count is cast to the reals.

**Definition 1.2 (Lower endpoint of a digit cell).**

$$\forall d \in \mathbb{N}, \forall j \in \mathbb{N}, \operatorname{low}\left(d, j\right) = d \cdot 10^{j}$$

*Formalization.* `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitCounts.low` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The digit is cast to the reals and j is a natural exponent.

**Definition 1.3 (Upper endpoint clipped at the cutoff).**

$$\forall d \in \mathbb{N}, \forall j \in \mathbb{N}, \forall N \in \mathbb{R}, \operatorname{high}\left(d, j, N\right) = \operatorname{max}\left(\operatorname{low}\left(d, j\right), \operatorname{min}\left(N, (d + 1) \cdot 10^{j}\right)\right)$$

*Formalization.* `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitCounts.high` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Cutting off at N never puts the end below low(d,j).

**Definition 1.4 (Half-open interval clipped at the cutoff).**

$$\forall d \in \mathbb{N}, \forall j \in \mathbb{N}, \forall N \in \mathbb{R}, \operatorname{clipped}\left(d, j, N\right) = \operatorname{Ico}\left(\operatorname{low}\left(d, j\right), \operatorname{high}\left(d, j, N\right)\right)$$

*Formalization.* `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitCounts.clipped` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The interval is empty when its endpoints coincide.

**Theorem 1.5 (Inclusive prime counts by leading digit).**

$$\forall N \in \mathbb{R}, \forall d \in \mathbb{N}, \operatorname{PsiEstimate} \land 1 \leq d \land d \leq 9 \land 2 \leq N \land 38 \leq \log\left(N\right) \longrightarrow \left|\operatorname{primeLeading}\left(d, N\right) - \int_{2}^{N} \frac{\operatorname{weight}\left(d, t\right)}{\log\left(t\right)} dt\right| \leq 20 \cdot \log\left(N\right) \cdot \sqrt{N} + 50000 \cdot \log\left(N\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitCounts.leading_count_approx` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The numerator counts natural primes p with p at most N and with the specified leading digit. The strict cutoff splits into disjoint half-open digit intervals. The possible prime exactly at N contributes at most one.

Subtract strict prime counts at the endpoints of each interval and apply the explicit prime-count error. The square-root errors over the complete decades form a geometric sum, and a separate bound covers the current partial decade.

## References

- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitCounts.clipped`
- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitCounts.high`
- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitCounts.leading_count_approx`
- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitCounts.low`
- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitCounts.primeLeading`
- Dependency: [D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry](DigitGeometry.md)
- Dependency: [D5/S3/Analytic/Asymptotics/PrimeDigits/PrimeApprox](PrimeApprox.md)
