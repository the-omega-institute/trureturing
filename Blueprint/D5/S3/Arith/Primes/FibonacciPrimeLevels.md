# Prime witnesses for Fibonacci fixed-point orders

## Abstract

Every positive Fibonacci fixed-point order has infinitely many prime witnesses.

**Definition 1.1 (First attainment of a fixed point).**

$$\forall k,n \in \mathbb{N}, n \in \Lambda_{k} \iff \operatorname{IsLeast}(\{j \in \mathbb{N} \mid z(z^{j}(n)) = z^{j}(n)\}, k)$$

*Formalization.* `D5/S3/Arith/Primes/FibonacciPrimeLevels.fixedOrderLevel` (`✓ std3`).

*Citation.* Molly Fitzgibbons, Mohammad Javaheri, Steven J. Miller, and Amanda Verga (2025). *Dynamics of the Fibonacci Order of Appearance Map*. DOI: [10.1080/00150517.2025.2515497](https://doi.org/10.1080/00150517.2025.2515497). URL: <https://web.williams.edu/Mathematics/sjmiller/public_html/math/papers/FixedPointFibPaper_SMALL2023_ver50g.pdf>.

*Commentary.*

The Lean rank z(n) is the infimum of the set of positive Fibonacci zero indices for n. For a positive modulus n, it is the least positive index d for which n divides F_d. The recurrence step on pairs of residues modulo n is a permutation, so the pair (0, 1) returns and a positive zero index exists. The order α(n) is the first step j at which the j-th iterate of z at n is fixed. It is zero when n starts at a fixed point.

**Theorem 1.2 (Infinitely many primes at each positive order).**

$$\forall k \ge 1, |\{p \mid \operatorname{Prime}(p), p \in \Lambda_{k}\}| = \infty$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/FibonacciPrimeLevels.prime_level_infinite` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Molly Fitzgibbons, Mohammad Javaheri, Steven J. Miller, and Amanda Verga (2025). *Dynamics of the Fibonacci Order of Appearance Map*. DOI: [10.1080/00150517.2025.2515497](https://doi.org/10.1080/00150517.2025.2515497). URL: <https://web.williams.edu/Mathematics/sjmiller/public_html/math/papers/FixedPointFibPaper_SMALL2023_ver50g.pdf>.

*Commentary.*

The set inside the cardinality consists of primes p with α(p) = k.

For odd n, put x = F_n. The Fibonacci addition and Cassini identities give F_(5n) = 5x(5x²(x² − 1) + 1). The last factor is coprime to 5x. Iteration gives exact 5-adic valuation d at F_(5^d), and the least-zero divisibility law gives z(5^d) = 5^d. For each d ≥ 1, a prime divisor of the last factor at n = 5^d has rank 5^(d+1). These primes have order one and are distinct by rank.

For a prime r > 5, F_r > 1 and each prime divisor q of F_r has rank r, since its rank is a divisor of r and cannot be one. The small-prime ranks give q > 5. If r has positive order, then q differs from r and its order is one greater. Taking the least prime factor defines an injective lift because its rank recovers r. Iterating the lift gives an infinite set at each positive order.

**Theorem 1.3 (The relatively prime order-level question).**

$$\forall k \ge 1, \exists S \subseteq \Lambda_{k}, |S| = \infty, (\forall n \in S, 0 < n), \operatorname{PairwiseCoprime}(S)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/FibonacciPrimeLevels.exists_infinite_pairwise_coprime_fixed_order` (`✓ std3`). ∎

*Resolves.* `Problems/fitzgibbons-javaheri-miller-verga-fibonacci-order-levels` (proved) by `D5/S3/Arith/Primes/FibonacciPrimeLevels.exists_infinite_pairwise_coprime_fixed_order`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"fitzgibbons-javaheri-miller-verga-fibonacci-order-levels","declaration_gid":"D5/S3/Arith/Primes/FibonacciPrimeLevels.exists_infinite_pairwise_coprime_fixed_order","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Molly Fitzgibbons, Mohammad Javaheri, Steven J. Miller, and Amanda Verga (2025). *Dynamics of the Fibonacci Order of Appearance Map*. DOI: [10.1080/00150517.2025.2515497](https://doi.org/10.1080/00150517.2025.2515497). URL: <https://web.williams.edu/Mathematics/sjmiller/public_html/math/papers/FixedPointFibPaper_SMALL2023_ver50g.pdf>.

*Commentary.*

Fitzgibbons, Javaheri, Miller and Verga ask whether every positive order k admits infinitely many relatively prime integers. For each k, the infinite set of primes of exact order k consists of positive integers, and its distinct elements are coprime.

A separate deduction uses the paper’s Theorem 2.4 for infinite predecessor levels and Carmichael’s primitive-divisor theorem at indices above 12. The proof here starts with the quintuple-index identity and uses the least-zero divisibility law for each prime lift.

## References

- Truth anchor: `D5/S3/Arith/Primes/FibonacciPrimeLevels.exists_infinite_pairwise_coprime_fixed_order`
- Truth anchor: `D5/S3/Arith/Primes/FibonacciPrimeLevels.fixedOrderLevel`
- Truth anchor: `D5/S3/Arith/Primes/FibonacciPrimeLevels.prime_level_infinite`
- Dependency: [D5/S3/Arith/FibonacciAtomic/TimeSampling](../FibonacciAtomic/TimeSampling.md)
