# Euler's totient and squarefree numbers

## Abstract

Euler's totient counts coprime residues, and it is the product of p - 1 over the prime divisors exactly for squarefree numbers.

All letters stand for natural numbers, except that s is a finite list of natural numbers. A number is squarefree when one is the only number whose square divides it.

**Theorem 1.1 (The totient counts the smaller coprime numbers).**

$${(\forall n, {(\exists s, \left(\operatorname{totient}\left(n\right) = \operatorname{length}\left(s\right) \land \operatorname{distinct}\left(s\right)\right) \land {(\forall k, \operatorname{mem}\left(k, s\right) \Leftrightarrow \left(k < n \land \operatorname{gcd}\left(k, n\right) = 1\right))})})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Factorization/PrimeExponents/SquarefreeTotient.totient_counts_coprime_numbers` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The list has every k < n with gcd(k, n) = 1 exactly once. For n = 1 it consists of the number 0.

This is Omega.Arithmetic.totient_eq_length.

**Theorem 1.2 (The totient formula characterizes squarefree numbers).**

$${(\forall d, 0 < d \Rightarrow \left({(\exists s, \operatorname{distinct}\left(s\right) \land \operatorname{primeDivisors}\left(s, d\right))} \land {(\forall s, \left(\operatorname{distinct}\left(s\right) \land \operatorname{primeDivisors}\left(s, d\right)\right) \Rightarrow \left(\operatorname{squarefree}\left(d\right) \Leftrightarrow \operatorname{totient}\left(d\right) = \operatorname{product}\left(p, s, p - 1\right)\right))}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Factorization/PrimeExponents/SquarefreeTotient.squarefree_iff_totient_is_product` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

primeDivisors(s, d) says that the entries of s are exactly the prime divisors of d. Such a list exists, and the equivalence holds for each of them. For d = 1 the list is empty and both sides are true.

This is Omega.Arithmetic.squarefree_iff_totient_eq_prod with Omega.Arithmetic.distinct_primeDivisors and Omega.Arithmetic.mem_primeDivisors_iff.

## References

- Truth anchor: `D5/S3/Factorization/PrimeExponents/SquarefreeTotient.squarefree_iff_totient_is_product`
- Truth anchor: `D5/S3/Factorization/PrimeExponents/SquarefreeTotient.totient_counts_coprime_numbers`
