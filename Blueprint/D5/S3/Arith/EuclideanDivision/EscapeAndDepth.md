# Prime escape and quarter depth as equivalences

## Abstract

Exact conditions for a prime divisor outside a list and for a quarter depth to meet a bound.

All letters stand for natural numbers, except that s is a finite list of natural numbers. The product prod(s) of the empty list is 1, and mem(p, s) says that p occurs in s. A number is prime when it is greater than 1 and its only divisors are 1 and itself. The remainder of a on division by b is written rem(a, b).

The quarter depth quarterDepth(c, d, p, q) starts from the threshold 4dp and multiplies it by 4 until it exceeds cq. Its value is the number of multiplications, with cq as an upper limit on that number.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (When a prime escapes the list).**

$${(\forall s, {(\exists p, \left(\operatorname{prime}\left(p\right) \land \operatorname{divides}\left(p, \operatorname{prod}\left(s\right) + 1\right)\right) \land \left(\neg \operatorname{mem}\left(p, s\right)\right))} \Leftrightarrow 0 < \operatorname{prod}\left(s\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/EuclideanDivision/EscapeAndDepth.prime_escape_iff_prod_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The entries of s need not be prime. If 0 occurs in s, the successor of the product is 1, which has no prime divisor.

This is Omega.Arithmetic.prime_escape_iff_prod_pos. The implication from right to left is the theorem euclid_prime_escape of the module on the arithmetic horizon.

**Theorem 1.2 (Members of the list leave remainder one).**

$${(\forall s, p, \left(1 < p \land \operatorname{mem}\left(p, s\right)\right) \Rightarrow \operatorname{rem}\left(\operatorname{prod}\left(s\right) + 1, p\right) = 1)}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/EuclideanDivision/EscapeAndDepth.remainder_succ_prod_eq_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The product may be zero, and p need not be prime.

This is Omega.Arithmetic.NatList.remainder_succ_prod_eq_one.

**Theorem 1.3 (The quarter depth is the least sufficient depth).**

$${(\forall c, d, p, q, N, \left(0 < d \land 0 < p\right) \Rightarrow \left(\operatorname{quarterDepth}\left(c, d, p, q\right) \le N \Leftrightarrow c \cdot q < d \cdot p \cdot 4^{N + 1}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/EuclideanDivision/EscapeAndDepth.quarter_depth_le_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive d and p the quarter depth is therefore the least N with cq < dp·4^(N+1). No condition is placed on c or q.

This is Omega.Arithmetic.quarterDepth_integer_iff. The implication from left to right is the theorem quarterDepth_integer_sound of the module on the arithmetic horizon.

## References

- Truth anchor: `D5/S3/Arith/EuclideanDivision/EscapeAndDepth.prime_escape_iff_prod_pos`
- Truth anchor: `D5/S3/Arith/EuclideanDivision/EscapeAndDepth.quarter_depth_le_iff`
- Truth anchor: `D5/S3/Arith/EuclideanDivision/EscapeAndDepth.remainder_succ_prod_eq_one`
