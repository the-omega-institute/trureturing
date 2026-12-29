# Unique factorization and prime exponents

## Abstract

Unique factorization of positive natural numbers, and the prime exponents that determine a number and its divisors.

All letters stand for natural numbers, except that s and t are finite lists of natural numbers. v(p, n) is the exponent of the prime p in the positive number n, the number of times n can be divided by p without remainder. The product prod(s) of the empty list is 1.

**Theorem 1.1 (Every positive number is a product of primes in one way up to order).**

$${(\forall n, 0 < n \Rightarrow {(\exists s, \left(\operatorname{allPrime}\left(s\right) \land \operatorname{prod}\left(s\right) = n\right) \land {(\forall t, \left(\operatorname{allPrime}\left(t\right) \land \operatorname{prod}\left(t\right) = n\right) \Rightarrow \operatorname{rearrangement}\left(t, s\right))})})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Factorization/PrimeExponents/PrimePowerDecomposition.prime_list_unique_up_to_order` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The entries of a list may repeat. For n = 1 the list is empty.

This is Omega.Arithmetic.unique_prime_factorization.

**Theorem 1.2 (The prime powers over a list multiply to the number exactly when the list has all prime divisors).**

$${(\forall n, s, \left(\left(0 < n \land \operatorname{allPrime}\left(s\right)\right) \land \operatorname{distinct}\left(s\right)\right) \Rightarrow \left(\operatorname{prod}\left(\operatorname{powers}\left(s, n\right)\right) = n \Leftrightarrow {(\forall p, \left(\operatorname{prime}\left(p\right) \land \operatorname{divides}\left(p, n\right)\right) \Rightarrow \operatorname{mem}\left(p, s\right))}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Factorization/PrimeExponents/PrimePowerDecomposition.prime_power_product_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

powers(s, n) is the list of the numbers p ^ v(p, n) for the entries p of s. Primes in the list that do not divide n contribute the factor 1.

This is Omega.Arithmetic.prod_powers_valuation_iff.

**Theorem 1.3 (Divisibility and equality are read off the exponents).**

$${(\forall a, b, \left(0 < a \land 0 < b\right) \Rightarrow \left(\left(\operatorname{divides}\left(a, b\right) \Leftrightarrow {(\forall p, \operatorname{prime}\left(p\right) \Rightarrow \operatorname{v}\left(p, a\right) \le \operatorname{v}\left(p, b\right))}\right) \land \left(a = b \Leftrightarrow {(\forall p, \operatorname{prime}\left(p\right) \Rightarrow \operatorname{v}\left(p, a\right) = \operatorname{v}\left(p, b\right))}\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Factorization/PrimeExponents/PrimePowerDecomposition.exponents_decide_divisibility` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

This is Omega.Arithmetic.dvd_iff_valuation_le and Omega.Arithmetic.eq_iff_valuation_eq.

## References

- Truth anchor: `D5/S3/Factorization/PrimeExponents/PrimePowerDecomposition.exponents_decide_divisibility`
- Truth anchor: `D5/S3/Factorization/PrimeExponents/PrimePowerDecomposition.prime_list_unique_up_to_order`
- Truth anchor: `D5/S3/Factorization/PrimeExponents/PrimePowerDecomposition.prime_power_product_iff`
