# The product formula for rational numbers

## Abstract

For a nonzero rational number the absolute value times the p-adic sizes at all primes is one, and only finitely many sizes differ from one.

x and y are fractions with an integer numerator and a positive denominator, reduced or not. Two fractions are equivalent when they have the same value. v(p, x) is the exponent of the prime p in the numerator minus its exponent in the denominator, and size(p, x) is the p-adic size of x, an exact fraction. The size of zero is zero.

**Theorem 1.1 (The p-adic size is a prime power and is multiplicative).**

$${(\forall p, \operatorname{prime}\left(p\right) \Rightarrow \left(\left({(\forall x, \left(\neg x \equiv 0\right) \Rightarrow \operatorname{size}\left(p, x\right) = p^{-\operatorname{v}\left(p, x\right)})} \land {(\forall x, y, x \equiv y \Rightarrow \operatorname{size}\left(p, x\right) = \operatorname{size}\left(p, y\right))}\right) \land {(\forall x, y, \operatorname{size}\left(p, x \cdot y\right) \equiv \operatorname{size}\left(p, x\right) \cdot \operatorname{size}\left(p, y\right))}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Factorization/PrimeExponents/RatioProductFormula.padic_size_laws` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The second and the third statement include zero.

This is Omega.Arithmetic.padicNorm_eq_zpow, Omega.Arithmetic.padicNorm_congr and Omega.Arithmetic.padicNorm_mul.

**Theorem 1.2 (Only finitely many sizes differ from one).**

$${(\forall x, \left(\neg x \equiv 0\right) \Rightarrow {(\exists s, \operatorname{distinct}\left(s\right) \land {(\forall p, \operatorname{mem}\left(p, s\right) \Leftrightarrow \left(\operatorname{prime}\left(p\right) \land \left(\neg \operatorname{size}\left(p, x\right) \equiv 1\right)\right))})})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Factorization/PrimeExponents/RatioProductFormula.finitely_many_sizes_differ_from_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

s is a finite list of natural numbers without repetitions.

This is Omega.Arithmetic.rational_padic_norm_finite_support.

**Theorem 1.3 (The product formula with its exact range).**

$${(\forall x, s, \left(\left(\left(\neg x \equiv 0\right) \land \operatorname{allPrime}\left(s\right)\right) \land \operatorname{distinct}\left(s\right)\right) \Rightarrow \left(\operatorname{abs}\left(x\right) \cdot \operatorname{product}\left(p, s, \operatorname{size}\left(p, x\right)\right) \equiv 1 \Leftrightarrow {(\forall p, \left(\operatorname{prime}\left(p\right) \land \left(\neg \operatorname{size}\left(p, x\right) \equiv 1\right)\right) \Rightarrow \operatorname{mem}\left(p, s\right))}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Factorization/PrimeExponents/RatioProductFormula.product_is_one_iff_list_covers` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

product(p, s, size(p, x)) is the product of the sizes over the primes p in the list s. The product over all primes has this meaning, because all other factors are one. A list that misses a prime with a size different from one gives a product different from one.

This is Omega.Arithmetic.rational_padic_product_formula_iff.

## References

- Truth anchor: `D5/S3/Factorization/PrimeExponents/RatioProductFormula.finitely_many_sizes_differ_from_one`
- Truth anchor: `D5/S3/Factorization/PrimeExponents/RatioProductFormula.padic_size_laws`
- Truth anchor: `D5/S3/Factorization/PrimeExponents/RatioProductFormula.product_is_one_iff_list_covers`
