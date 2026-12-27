# The exact order of an element by stripping prime factors

## Abstract

Stripping prime factors from an exponent m with x^m = 1 computes the exact order of x.

The element x belongs to a monoid, which need not be commutative. Elements are compared by an equivalence relation that products respect, written = here, and a test decides whether an element is equal to one. The letters k, m and p stand for natural numbers, and s is a finite list of natural numbers.

The number ord(x, s, m) is computed as follows. For each number of the list s in turn, the exponent, which starts with m, is divided by that number as long as the quotient is exact and the power of x with the new exponent is still one. The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (The stripped exponent is the exact order).**

$${(\forall x, s, m, \left(\left(0 < m \land x^{m} = 1\right) \land {(\forall p, \left(\operatorname{prime}\left(p\right) \land \operatorname{divides}\left(p, m\right)\right) \Rightarrow \operatorname{mem}\left(p, s\right))}\right) \Rightarrow \left(\left(\left(0 < \operatorname{ord}\left(x, s, m\right) \land \operatorname{divides}\left(\operatorname{ord}\left(x, s, m\right), m\right)\right) \land x^{\operatorname{ord}\left(x, s, m\right)} = 1\right) \land {(\forall k, x^{k} = 1 \Leftrightarrow \operatorname{divides}\left(\operatorname{ord}\left(x, s, m\right), k\right))}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/Cyclic/StrippedExactOrder.stripped_exponent_is_order` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The list must contain every prime divisor of m. Repetitions and other numbers in the list do no harm.

This is Omega.ExactOrder.orderBy_exact.

**Theorem 1.2 (Which primes the list must contain).**

$${(\forall x, s, m, \left(\left(0 < m \land x^{m} = 1\right) \land {(\forall p, \operatorname{mem}\left(p, s\right) \Rightarrow \operatorname{prime}\left(p\right))}\right) \Rightarrow \left({(\forall k, x^{k} = 1 \Leftrightarrow \operatorname{divides}\left(\operatorname{ord}\left(x, s, m\right), k\right))} \Leftrightarrow {(\forall p, \left(\operatorname{prime}\left(p\right) \land {(\exists k, m = p \cdot k \land x^{k} = 1)}\right) \Rightarrow \operatorname{mem}\left(p, s\right))}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/Cyclic/StrippedExactOrder.stripped_exponent_is_order_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here all entries of the list are prime. Only the primes p are needed for which p divides m and x^(m/p) = 1.

This is Omega.ExactOrder.orderBy_exact_iff.

## References

- Truth anchor: `D5/S3/FiniteGroups/Cyclic/StrippedExactOrder.stripped_exponent_is_order`
- Truth anchor: `D5/S3/FiniteGroups/Cyclic/StrippedExactOrder.stripped_exponent_is_order_iff`
