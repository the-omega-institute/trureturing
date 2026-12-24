# Prime divisibility in OEIS A115047

## Abstract

The initial term of OEIS A115047 refutes Somos's prime divisibility conjecture.

**Definition 1.1 (The A115047 recurrence).**

$$\operatorname{a}\left(3\right) = 1,\quad\forall n \in \mathbb{N},\; n < 3 \Rightarrow \operatorname{a}\left(n\right) = 0,\quad\forall n \in \mathbb{N},\; 3 < n \Rightarrow \operatorname{a}\left(n\right) = \sum_{1 \leq i \leq n - 3} \frac{\operatorname{choose}\left(n - 4, i - 1\right) \operatorname{choose}\left(n, i + 1\right) \operatorname{a}\left(i + 2\right) \operatorname{a}\left(n - i\right) i (n - i - 2)}{2(n - 1)}$$

*Formalization.* `D5/S3/Arith/Recurrence/SomosA115047PrimeDivisibilityRefutation.a` (`✓ std3`).

*Citation.* Michael Somos (2014). *OEIS A115047, Zograf's recurrence and the prime divisibility conjecture*. URL: <https://oeis.org/A115047>.

*Commentary.*

The OEIS entry starts at index 3 with a(3) = 1. The recurrence uses ordinary binomial coefficients and rational division. For n > 3 and 1 <= i <= n - 3, both recursive indices i + 2 and n - i lie between 3 and n - 1. The extension by zero below 3 gives a total function on the natural numbers.

**Definition 1.2 (Somos's conjecture).**

$$claim \Leftrightarrow (\forall n \in \mathbb{N},\; 3 \le n \Rightarrow \left(\operatorname{Prime}\left(n\right) \Rightarrow \left(\exists k \in \mathbb{Z},\; \operatorname{a}\left(n\right) = ((n: \mathbb{Z}) \cdot k: \mathbb{Q})\right)\right))$$

*Formalization.* `D5/S3/Arith/Recurrence/SomosA115047PrimeDivisibilityRefutation.claim` (`✓ std3`).

*Citation.* Michael Somos (2014). *OEIS A115047, Zograf's recurrence and the prime divisibility conjecture*. URL: <https://oeis.org/A115047>.

*Commentary.*

In the COMMENTS of OEIS A115047, revision 70, Michael Somos writes, "I conjecture that a(n) is divisible by n if n is a prime." The index starts at 3 and the multiplier is an integer. The product is formed in the integers and then embedded in the rationals.

**Theorem 1.3 (The counterexample at index three).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/SomosA115047PrimeDivisibilityRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/somos-a115047-prime-divisibility` (refuted) by `D5/S3/Arith/Recurrence/SomosA115047PrimeDivisibilityRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"somos-a115047-prime-divisibility","declaration_gid":"D5/S3/Arith/Recurrence/SomosA115047PrimeDivisibilityRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Michael Somos (2014). *OEIS A115047, Zograf's recurrence and the prime divisibility conjecture*. URL: <https://oeis.org/A115047>.

*Commentary.*

The index 3 is prime and a(3) = 1 by the base clause. The conjecture would give 1 = 3k for some integer k, but 1 has remainder 1 modulo 3. The same counterexample lies outside the domain of a claim restricted to primes above 3.

## References

- Truth anchor: `D5/S3/Arith/Recurrence/SomosA115047PrimeDivisibilityRefutation.a`
- Truth anchor: `D5/S3/Arith/Recurrence/SomosA115047PrimeDivisibilityRefutation.claim`
- Truth anchor: `D5/S3/Arith/Recurrence/SomosA115047PrimeDivisibilityRefutation.result`
