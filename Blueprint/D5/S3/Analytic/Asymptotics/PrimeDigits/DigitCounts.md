# Inclusive prime counts by leading digit

## Abstract

The numerator counts natural primes p with p at most N and with the specified leading digit. The strict cutoff splits into disjoint half-open digit intervals. The possible prime exactly at N contributes at most one.

**Theorem 1.1 (Inclusive prime counts by leading digit).**

$$\forall N \in \mathbb{R}, \forall d \in \mathbb{N}, \operatorname{PsiEstimate} \land 1 \leq d \leq 9 \land 2 \leq N \land 38 \leq \log(N) \longrightarrow \left|\left(\pi_{d}\right)\left(N\right) - \int_{2}^{N} \frac{\left(w_{d}\right)\left(t\right)}{\log(t)} dt\right| \leq 20 \cdot \log(N) \cdot \sqrt{N} + 50000 \cdot \log(N)$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitCounts.leading_count_approx` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The numerator counts natural primes p with p at most N and with the specified leading digit. The strict cutoff splits into disjoint half-open digit intervals. The possible prime exactly at N contributes at most one.

Subtract strict prime counts at the endpoints of each interval and apply the explicit prime-count error. The square-root errors over the complete decades form a geometric sum, and a separate bound covers the current partial decade.

## References

- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitCounts.leading_count_approx`
- Dependency: [D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry](DigitGeometry.md)
- Dependency: [D5/S3/Analytic/Asymptotics/PrimeDigits/PrimeApprox](PrimeApprox.md)
