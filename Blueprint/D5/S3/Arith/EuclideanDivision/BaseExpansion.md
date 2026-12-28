# Digit expansions by repeated division

## Abstract

Repeated division by a base of at least two gives the unique finite digit expansion.

All letters stand for natural numbers, except that s is a finite list of natural numbers. Divide a number N repeatedly by the base B, with remainder. The number left after i divisions is Q(i), with Q(0) = N, and the remainder of Q(i) on division by B is the digit d(i). The number of divisions that take N to zero is K. When the base and the number vary, these are written Q(B, N, i), d(B, N, i) and K(B, N).

A list of digits starts with the lowest one. The number value(B, s) is the sum of its entries weighted by the powers of B, and below(B, s) says that all entries are smaller than B. The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (The number of digits).**

$${(\forall B, N, K, \left(\left(2 \le B \land 0 < N\right) \land K = \operatorname{K}\left(B, N\right)\right) \Rightarrow \left({(\forall k, \left(B^{\operatorname{pred}\left(k\right)} \le N \land N < B^{k}\right) \Leftrightarrow k = K)} \land {(\forall i, \operatorname{Q}\left(B, N, i\right) = \operatorname{quot}\left(N, B^{i}\right) \land \left(0 < \operatorname{Q}\left(B, N, i\right) \Leftrightarrow i < K\right))}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/EuclideanDivision/BaseExpansion.digit_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here pred(k) is k - 1 for k > 0 and pred(0) = 0, and quot(a, b) is the quotient of a by b, rounded down. The number of digits is thus characterized by powers of B, without a logarithm.

These are Omega.Arithmetic.limb_count_iff, limbQuotient_eq_quotient_pow and limbQuotient_pos_iff_lt_count.

**Theorem 1.2 (The digits give back the number).**

$${(\forall B, N, K, \left(2 \le B \land K = \operatorname{K}\left(B, N\right)\right) \Rightarrow \left(\left({(\forall i, \operatorname{d}\left(B, N, i\right) < B)} \land N = {\sum_{i < K} \operatorname{d}\left(B, N, i\right) \cdot B^{i}}\right) \land \left(0 < N \Rightarrow 0 < \operatorname{d}\left(B, N, \operatorname{pred}\left(K\right)\right)\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/EuclideanDivision/BaseExpansion.digits_reconstruct` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The last clause says that the top digit is not zero. For N = 0 there are no divisions, and the sum is empty.

These are Omega.Arithmetic.limbDigit_lt, limb_reconstruct and limb_digits.

**Theorem 1.3 (Every number has exactly one digit expansion).**

$${(\forall B, N, 2 \le B \Rightarrow \left(\left({(\forall s, \left(\left(\operatorname{below}\left(B, s\right) \land {(s = \operatorname{list}\left(0\right) \lor \operatorname{properTop}\left(s\right))}\right) \land \operatorname{value}\left(B, s\right) = N\right) \Leftrightarrow s = \operatorname{expansion}\left(B, N\right))} \land \left(0 < N \Rightarrow \left(\operatorname{length}\left(\operatorname{expansion}\left(B, N\right)\right) = \operatorname{K}\left(B, N\right) \land {(\forall i, i < \operatorname{K}\left(B, N\right) \Rightarrow \operatorname{entry}\left(\operatorname{expansion}\left(B, N\right), i\right) = \operatorname{d}\left(B, N, i\right))}\right)\right)\right) \land \operatorname{expansion}\left(B, 0\right) = \operatorname{list}\left(0\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/EuclideanDivision/BaseExpansion.expansion_unique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here list(0) is the list with the single entry 0, and properTop(s) says that s is not empty and that its last entry, the top digit, is not zero. For N > 0 the expansion consists of the K successive remainders.

These are Omega.Arithmetic.limbExpansion_unique, limbExpansion_of_pos, limbs_spec and limbExpansion_zero.

## References

- Truth anchor: `D5/S3/Arith/EuclideanDivision/BaseExpansion.digit_count`
- Truth anchor: `D5/S3/Arith/EuclideanDivision/BaseExpansion.digits_reconstruct`
- Truth anchor: `D5/S3/Arith/EuclideanDivision/BaseExpansion.expansion_unique`
