# The Step-Five Case of Remark 1.6

## Abstract

Odd lengths dividing the Fibonacci sum at step five.

**Theorem 1.1 (Primes yielding odd divisibility lengths).**

$$\forall p\in\mathbb{N}, \operatorname{Nat.Prime}(p) \land (p \bmod 30=17 \lor p \bmod 30=23) \implies (\operatorname{Odd}(\operatorname{Nat.fib}(2\cdot p)) \land \operatorname{Nat.fib}(2\cdot p) \mid \sum_{i \in \operatorname{Finset.range}(\operatorname{Nat.fib}(2\cdot p))} \operatorname{Nat.fib}(5\cdot(i+1)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/MandalMohanStepFive.prime_family` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sagar Mandal and Mohan (2026). *Integral Means of Fibonacci Numbers: Divisibility, Density, and Arithmetic Structure*. DOI: [10.48550/arXiv.2611.32519](https://doi.org/10.48550/arXiv.2611.32519). URL: <https://arxiv.org/html/2611.32519v1#S1.Thmtheorem19>.

*Commentary.*

The Fibonacci matrix has order 4p modulo the Fibonacci number at index 2p. Its 2p-th power is scalar modulo that number, and the determinant gives a scalar square of one. Fibonacci strong divisibility and the scalar value exclude smaller orders.

The [proof of Theorem 1.27(4)(b)](https://arxiv.org/html/2611.32519v1#S3.p60.1) gives the Fibonacci number at index 2p congruent to minus one modulo 4p for primes in the classes 17 and 23 modulo 30. The fifth power of the Fibonacci matrix minus the identity has determinant minus eleven. The Fibonacci number at index 2p is 3 or 8 modulo eleven, so this determinant is a unit. Canceling the matrix factor in the geometric sum gives a zero off-diagonal entry.

**Theorem 1.2 (Unbounded odd divisibility lengths at offset zero and step five).**

$$\forall B\in\mathbb{N}, \exists n\in\mathbb{N}, \operatorname{max}(B,1)<n \land \operatorname{Odd}(n) \land n \mid \sum_{i \in \operatorname{Finset.range}(n)} \operatorname{Nat.fib}(5\cdot(i+1))$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/MandalMohanStepFive.result` (`✓ std3`). ∎

*Resolves.* `Problems/mandal-mohan-step-five-remark-1-6` (proved) by `D5/S3/Arith/Recurrence/MandalMohanStepFive.result` and `D5/S3/Arith/Recurrence/MandalMohanStepFive.prime_family`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"mandal-mohan-step-five-remark-1-6","declaration_gid":"D5/S3/Arith/Recurrence/MandalMohanStepFive.result","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"mandal-mohan-step-five-remark-1-6","declaration_gid":"D5/S3/Arith/Recurrence/MandalMohanStepFive.prime_family","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Sagar Mandal and Mohan (2026). *Integral Means of Fibonacci Numbers: Divisibility, Density, and Arithmetic Structure*. DOI: [10.48550/arXiv.2611.32519](https://doi.org/10.48550/arXiv.2611.32519). URL: <https://arxiv.org/html/2611.32519v1#S1.Thmtheorem19>.

*Commentary.*

Dirichlet's theorem supplies arbitrarily large primes in the class 17 modulo 30. Their Fibonacci values at twice the prime index are unbounded. The summation index starts at zero, so the first term is the fifth Fibonacci number and the last is at index 5n. An odd divisibility length exists above every bound, so there are infinitely many such lengths for offset zero and step five in [Remark 1.6](https://arxiv.org/html/2611.32519v1#S1.Thmtheorem6).

## References

- Truth anchor: `D5/S3/Arith/Recurrence/MandalMohanStepFive.prime_family`
- Truth anchor: `D5/S3/Arith/Recurrence/MandalMohanStepFive.result`
