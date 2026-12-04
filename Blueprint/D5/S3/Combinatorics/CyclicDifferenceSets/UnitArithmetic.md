# Prime support of the cyclic modulus

## Abstract

Prime support of the cyclic modulus.

**Theorem 1.1 (Prime support of the cyclic modulus).**

$$\forall q \in \mathbb{N}, \operatorname{Even}\left(q\right) \land 8 \le q \land 2 \le \operatorname{SupportSize}\left(q\right) \land \operatorname{SupportSize}\left(q\right) \le 9 \Rightarrow q = 16 \lor \operatorname{UnionBound}\left(q\right) < q + 1$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/CyclicDifferenceSets/UnitArithmetic.prime_sum_bound_of_middle_support` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

SupportSize(q) is the number r of distinct primes dividing v = q² + q + 1. UnionBound(q) denotes (q + 1)S + (r − S)√q, with S the sum of the reciprocals of those primes.

Each prime divisor other than 3 is 1 modulo 3 because q has multiplicative order three modulo that prime. The smallest eligible primes bound the reciprocal sum from above and the product from below. For r = 2 through 9, the sufficient lower bounds on q are 10, 30, 92, 400, 2400, 15000, 1297, and 1297. The orders below those bounds for r = 2, 3, and 4 are checked by exact prime support. The only exception among even q ≥ 8 is q = 16.

For r ≥ 10, the product of (p − 1)⁴/p³ over the first ten eligible primes exceeds 16¹⁰. Each subsequent factor is at least 16. The comparison (q + 1)/√q > v to the power 1/4 then makes the inclusion–exclusion lower bound positive.

## References

- Truth anchor: `D5/S3/Combinatorics/CyclicDifferenceSets/UnitArithmetic.prime_sum_bound_of_middle_support`
