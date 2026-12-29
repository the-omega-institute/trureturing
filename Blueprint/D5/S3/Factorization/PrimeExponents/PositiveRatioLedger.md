# Prime exponents of positive rational numbers

## Abstract

Finitely supported integer exponents at the primes form a group isomorphic to the positive rational numbers; integrality and denominators are read off the exponents.

A ledger gives every prime an integer exponent, and from some bound on all exponents are zero. Two ledgers are equal when they agree at every prime, and they are added prime by prime. The value of a ledger a is the product of the powers p ^ a(p). Positive fractions are compared by value. v(p, x) is the exponent of the prime p in the numerator of x minus its exponent in the denominator.

**Theorem 1.1 (Ledgers and positive rational numbers are isomorphic groups).**

$$\left(\operatorname{group}\left(ledgers\right) \land \operatorname{group}\left(positiveRatios\right)\right) \land \operatorname{isomorphism}\left(value, ledgers, positiveRatios\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Factorization/PrimeExponents/PositiveRatioLedger.value_is_group_isomorphism` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Addition of ledgers corresponds to multiplication of fractions. The theorem names the inverse map, which records the exponents of a fraction.

This is Omega.Arithmetic.PrimeLedger.value_isomorphism with group_laws and positiveRatioGroup_laws.

**Theorem 1.2 (Ledgers are the functions with finite support).**

$${(\forall e, s, {(\forall p, \left(\operatorname{prime}\left(p\right) \land \operatorname{e}\left(p\right) \ne 0\right) \Rightarrow \operatorname{mem}\left(p, s\right))} \Rightarrow {(\exists a, \operatorname{exponents}\left(a\right) = e)})} \land {(\forall a, {(\exists s, \left(\operatorname{allPrime}\left(s\right) \land \operatorname{distinct}\left(s\right)\right) \land {(\forall p, \left(\operatorname{prime}\left(p\right) \land \operatorname{a}\left(p\right) \ne 0\right) \Rightarrow \operatorname{mem}\left(p, s\right))})} \land {(\forall s, \left(\left(\operatorname{allPrime}\left(s\right) \land \operatorname{distinct}\left(s\right)\right) \land {(\forall p, \left(\operatorname{prime}\left(p\right) \land \operatorname{a}\left(p\right) \ne 0\right) \Rightarrow \operatorname{mem}\left(p, s\right))}\right) \Rightarrow \operatorname{value}\left(a\right) \equiv \operatorname{product}\left(p, s, p^{\operatorname{a}\left(p\right)}\right))})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Factorization/PrimeExponents/PositiveRatioLedger.ledgers_have_finite_support` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

e is a function from the natural numbers to the integers, and s is a finite list. The first part says that every integer function whose nonzero values at primes lie in a finite list comes from a ledger. The second part says that for every ledger some finite list of different primes contains every prime with nonzero exponent, and that the product over any such list is the value.

This is Omega.Arithmetic.PrimeLedger.exists_of_finite_support, Omega.Arithmetic.mem_primesBelow_iff and Omega.Arithmetic.PrimeLedger.value_equivalent_product.

**Theorem 1.3 (A positive fraction is a natural number exactly when no exponent is negative).**

$${(\forall x, 0 < x \Rightarrow \left({(\exists n, x \equiv n)} \Leftrightarrow {(\forall p, \operatorname{prime}\left(p\right) \Rightarrow 0 \le \operatorname{v}\left(p, x\right))}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Factorization/PrimeExponents/PositiveRatioLedger.natural_iff_exponents_nonnegative` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

n is a natural number.

This is Omega.Arithmetic.isNatural_iff_exponents_nonneg.

**Theorem 1.4 (When a fraction rule applies to a number).**

$${(\forall N, a, b, \left(\left(\left(0 < N \land 0 < a\right) \land 0 < b\right) \land \operatorname{gcd}\left(a, b\right) = 1\right) \Rightarrow \left(\left(\operatorname{divides}\left(b, N\right) \Leftrightarrow \operatorname{divides}\left(b, N \cdot a\right)\right) \land \left(\operatorname{divides}\left(b, N\right) \Leftrightarrow {(\forall p, \operatorname{prime}\left(p\right) \Rightarrow 0 \le \operatorname{v}\left(p, N\right) + \operatorname{v}\left(p, a\right) - \operatorname{v}\left(p, b\right))}\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Factorization/PrimeExponents/PositiveRatioLedger.denominator_divides_iff_exponents_nonnegative` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The rule multiplies N by the fraction a / b in lowest terms and applies when the result is a natural number. The exponents are integers here, so their difference may be negative. Without lowest terms the first equivalence fails: for N = 1 and a = b = 2, b divides N * a but not N.

This is Omega.Arithmetic.reduced_fraction_guard.

## References

- Truth anchor: `D5/S3/Factorization/PrimeExponents/PositiveRatioLedger.denominator_divides_iff_exponents_nonnegative`
- Truth anchor: `D5/S3/Factorization/PrimeExponents/PositiveRatioLedger.ledgers_have_finite_support`
- Truth anchor: `D5/S3/Factorization/PrimeExponents/PositiveRatioLedger.natural_iff_exponents_nonnegative`
- Truth anchor: `D5/S3/Factorization/PrimeExponents/PositiveRatioLedger.value_is_group_isomorphism`
