# The numbers that finitely many remainders tell apart

## Abstract

How many numbers from zero on the remainders for a finite list of moduli tell apart: up to the least common multiple, and up to the product exactly for pairwise coprime moduli.

The moduli are the entries of a finite list s of natural numbers, and mem(m, s) says that m occurs in s. The product prod(s) and the least common multiple lcm(s) of the empty list are 1. All other letters stand for natural numbers, except k, which stands for a function on them.

The statement separates(s, N) says that two numbers below N with the same remainder for every modulus in s are equal. Division by zero leaves the whole number as remainder.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (The window of any moduli).**

$${(\forall s, N, \operatorname{separates}\left(s, N\right) \Leftrightarrow \left(\operatorname{lcm}\left(s\right) = 0 \lor N \le \operatorname{lcm}\left(s\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/EuclideanDivision/ResidueWindows.separates_iff_lcm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The least common multiple is zero exactly when zero is a modulus. The remainder for the modulus zero is the number itself, so then all numbers are told apart.

This is Omega.Arithmetic.NatList.separates_iff_lcm.

**Theorem 1.2 (The window ends at the product exactly for pairwise coprime moduli).**

$${(\forall s, {(\forall m, \operatorname{mem}\left(m, s\right) \Rightarrow 0 < m)} \Rightarrow \left(\operatorname{pairwiseCoprime}\left(s\right) \Leftrightarrow {(\forall N, \operatorname{separates}\left(s, N\right) \Leftrightarrow N \le \operatorname{prod}\left(s\right))}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/EuclideanDivision/ResidueWindows.coprime_iff_window_is_product` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

From left to right this is the bound for pairwise coprime moduli. From right to left the case N = prod(s) suffices. For the moduli 2 and 4 the numbers 0 and 4 have the same remainders, although both are below the product 8.

The clauses are Omega.Arithmetic.NatList.separates_iff_le_prod and separates_prod_iff.

**Theorem 1.3 (Remainders modulo powers of different primes).**

$${(\forall N, s, k, \left({(\forall p, \operatorname{mem}\left(p, s\right) \Rightarrow \operatorname{prime}\left(p\right))} \land \operatorname{distinct}\left(s\right)\right) \Rightarrow \left({(\forall x, y, \left(\left(x < N \land y < N\right) \land {(\forall p, \operatorname{mem}\left(p, s\right) \Rightarrow \operatorname{rem}\left(x, p^{\operatorname{k}\left(p\right)}\right) = \operatorname{rem}\left(y, p^{\operatorname{k}\left(p\right)}\right))}\right) \Rightarrow x = y)} \Leftrightarrow N \le \operatorname{prodOver}\left(s, \operatorname{powers}\left(k\right)\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/EuclideanDivision/ResidueWindows.prime_power_window_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here rem(x, m) is the remainder of x divided by m, distinct(s) says that no entry of s is repeated, and prodOver(s, powers(k)) is the product of p ^ k(p) over the entries p of s. An exponent may be zero, and then its prime contributes the factor 1.

With all exponents equal to 1 the primes in s tell the numbers below N apart exactly when N is at most their product.

This is Omega.Arithmetic.NatList.bounded_integer_crt_complete_iff.

## References

- Truth anchor: `D5/S3/Arith/EuclideanDivision/ResidueWindows.coprime_iff_window_is_product`
- Truth anchor: `D5/S3/Arith/EuclideanDivision/ResidueWindows.prime_power_window_iff`
- Truth anchor: `D5/S3/Arith/EuclideanDivision/ResidueWindows.separates_iff_lcm`
