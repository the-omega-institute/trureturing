# Primes and Euclid's lemma

## Abstract

Euclid's lemma characterizes the primes above one; a prime divides a list product iff it divides an entry.

All letters stand for natural numbers, except that s is a finite list of natural numbers. A number is prime when it is greater than 1 and its only divisors are 1 and itself. The product prod(s) of the empty list is 1, and mem(m, s) says that m occurs in s.

The module on Euclid's lemma states one direction of the first theorem with a proof that uses the ported library. The proofs here stay inside OmegaMath, to which the mathematics belongs.

**Theorem 1.1 (The primes are the numbers above one that divide a factor of every product they divide).**

$${(\forall p, \operatorname{prime}\left(p\right) \Leftrightarrow \left(1 < p \land {(\forall a, b, \operatorname{divides}\left(p, a \cdot b\right) \Rightarrow \left(\operatorname{divides}\left(p, a\right) \lor \operatorname{divides}\left(p, b\right)\right))}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/EuclideanDivision/PrimeCharacterization.prime_iff_dvd_mul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The direction from left to right is Euclid's lemma. Zero and one also have the divisor property; the condition 1 < p excludes them.

This is Omega.Arithmetic.isPrime_iff_dvd_mul.

**Theorem 1.2 (A prime divides a product exactly when it divides an entry).**

$${(\forall p, s, \operatorname{prime}\left(p\right) \Rightarrow \left(\operatorname{divides}\left(p, \operatorname{prod}\left(s\right)\right) \Leftrightarrow {(\exists m, \operatorname{mem}\left(m, s\right) \land \operatorname{divides}\left(p, m\right))}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/EuclideanDivision/PrimeCharacterization.prime_dvd_prod_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The list may be empty and may contain zero.

This is Omega.Arithmetic.NatList.prime_dvd_prod_iff.

## References

- Truth anchor: `D5/S3/Arith/EuclideanDivision/PrimeCharacterization.prime_dvd_prod_iff`
- Truth anchor: `D5/S3/Arith/EuclideanDivision/PrimeCharacterization.prime_iff_dvd_mul`
