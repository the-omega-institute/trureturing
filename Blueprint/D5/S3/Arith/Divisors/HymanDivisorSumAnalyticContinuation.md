# Divisor-sum Fourier coefficients at complex exponents

## Abstract

Analytic continuation of the fixed-mode divisor-sum formula.

**Theorem 1.1 (Continuation to the open right half-plane).**

$$\forall \tau \in \mathbb{R}, \forall N \in \mathbb{N}, N > 0 \Rightarrow \operatorname{HolomorphicOn}\left(A_{\tau}, H\right) \land \operatorname{HolomorphicOn}\left(M_{\tau,N}, H\right) \land (\forall k \in \mathbb{R}, k > 0 \Rightarrow (\left(A_{\tau}\right)\left(k\right) = \left(R_{\tau}\right)\left(k\right) \land \left(M_{\tau,N}\right)\left(k\right) = \exp\left(i \tau k \log N\right) \cdot \left(R_{\tau}\right)\left(k\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Divisors/HymanDivisorSumAnalyticContinuation.fixed_mode_analytic_continuation` (`✓ std3`). ∎

*Resolves.* `Problems/hyman-2026-divisor-sum-analytic-continuation` (proved) by `D5/S3/Arith/Divisors/HymanDivisorSumAnalyticContinuation.fixed_mode_analytic_continuation`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"hyman-2026-divisor-sum-analytic-continuation","declaration_gid":"D5/S3/Arith/Divisors/HymanDivisorSumAnalyticContinuation.fixed_mode_analytic_continuation","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* James M. Hyman (2026). *Leading Digits of Divisor Sums: Explicit Oscillations and the Diophantine Discrepancy of d(n)*. DOI: [10.48550/arXiv.2612.00707](https://doi.org/10.48550/arXiv.2612.00707). URL: <https://arxiv.org/abs/2612.00707v1>.

*Commentary.*

The domain H is the open right half-plane in the complex exponent k. The real-axis coefficient R is the prime Euler product of Equation (9) for the normalized divisor sum, at frequency tau, divided by the factor in Equation (7). The continued coefficient A replaces the logarithm of each prime-power geometric sum by the difference of the two logarithms in its quotient form.

The normalized local factors differ from one by a summable sequence uniformly on each smaller right half-plane. The product defines the coefficient on H, and multiplication by the exponential phase gives the finite-N main term M.

## References

- Truth anchor: `D5/S3/Arith/Divisors/HymanDivisorSumAnalyticContinuation.fixed_mode_analytic_continuation`
