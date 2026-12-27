# Words of remainders without redundancy

## Abstract

The remainders of a number for pairwise coprime moduli have no redundancy when all numbers below the product are in use: blind selections, distance, undetected errors and unseen overflow.

The moduli are the entries of a finite list s of natural numbers with product prod(s). The product of the empty list is 1. The word of a number is the list of its remainders. All letters except s, A and r stand for natural numbers, and rem(x, m) is the remainder of x divided by m.

A selection A is a Boolean function on the positions of the list, select(A, s) is the list of the entries at the positions where A is true, and len(s) is the number of entries. The distance dist(s, x, y) is the number of positions at which the words of x and y differ, separates(s, N) says that different numbers below N have different words, and same(s, x, y) that the words of x and y are equal.

A family r of numbers is a word, written word(s, r), when its value at every position is below the modulus there. It passes the check for N, written passes(s, N, r), when it is the word of a number below N. The statement at(s, i, m) says that m is the entry of s at position i.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (Leaving out one modulus, and distance one).**

$${(\forall s, \left(\operatorname{pairwiseCoprime}\left(s\right) \land 1 < \operatorname{prod}\left(s\right)\right) \Rightarrow \left(\left(\left(\left({(\exists A, \operatorname{prod}\left(\operatorname{select}\left(A, s\right)\right) < \operatorname{prod}\left(s\right) \land \operatorname{len}\left(\operatorname{select}\left(A, s\right)\right) + 1 = \operatorname{len}\left(s\right))} \land {(\forall A, \operatorname{prod}\left(\operatorname{select}\left(A, s\right)\right) < \operatorname{prod}\left(s\right) \Rightarrow \operatorname{len}\left(\operatorname{select}\left(A, s\right)\right) < \operatorname{len}\left(s\right))}\right) \land {(\forall x, y, \left(x < y \land y < \operatorname{prod}\left(s\right)\right) \Rightarrow 1 \le \operatorname{dist}\left(s, x, y\right))}\right) \land \operatorname{separates}\left(s, \operatorname{prod}\left(s\right)\right)\right) \land {(\exists x, y, \left(x < y \land y < \operatorname{prod}\left(s\right)\right) \land \operatorname{dist}\left(s, x, y\right) = 1)}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Coding/ResidueWordRedundancy.blind_selections_and_distance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first two clauses say that the largest number of moduli whose product is below prod(s) is one less than the number of all moduli. The last three clauses say that the smallest distance between the words of two different numbers below the product is 1.

The product is greater than 1 when there is at least one modulus and every modulus is greater than 1. If the product is 1, there is only the number 0 below it, and the last clause fails.

This is Omega.Arithmetic.NatList.full_crt_blind_count_distance_and_detection_limit.

**Theorem 1.2 (When the selected moduli no longer suffice).**

$${(\forall s, A, \operatorname{pairwiseCoprime}\left(s\right) \Rightarrow \left(\left(\neg \operatorname{separates}\left(\operatorname{select}\left(A, s\right), \operatorname{prod}\left(s\right)\right)\right) \Leftrightarrow \operatorname{prod}\left(\operatorname{select}\left(A, s\right)\right) < \operatorname{prod}\left(s\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Coding/ResidueWordRedundancy.selection_is_blind_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

This gives the product condition of the preceding theorem its meaning. A modulus equal to 1 can be left out without loss. If a modulus is 0, no number lies below the product, and both sides are false.

This is Omega.Arithmetic.NatList.not_separates_select_iff, with the case of the product 0 added.

**Theorem 1.3 (When the check rejects nothing).**

$${(\forall s, N, \operatorname{pairwiseCoprime}\left(s\right) \Rightarrow \left({(\forall r, \operatorname{word}\left(s, r\right) \Rightarrow \operatorname{passes}\left(s, N, r\right))} \Leftrightarrow \operatorname{prod}\left(s\right) \le N\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Coding/ResidueWordRedundancy.every_word_passes_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If all numbers below the product are in use, every word is correct and the check detects no error. If only the numbers below a smaller N are in use, the check rejects some word. If a modulus is 0, there are no words, and both sides are true.

This is Omega.Arithmetic.NatList.every_word_passes_iff, with the case of the product 0 added.

**Theorem 1.4 (One changed remainder gives the word of another number).**

$${(\forall s, x, i, m, t, \left(\left(\left(\operatorname{pairwiseCoprime}\left(s\right) \land \operatorname{at}\left(s, i, m\right)\right) \land t < m\right) \land t \ne \operatorname{rem}\left(x, m\right)\right) \Rightarrow {(\exists y, \left(\left(y < \operatorname{prod}\left(s\right) \land \operatorname{rem}\left(y, m\right) = t\right) \land {(\forall j, l, \left(\operatorname{at}\left(s, j, l\right) \land j \ne i\right) \Rightarrow \operatorname{rem}\left(x, l\right) = \operatorname{rem}\left(y, l\right))}\right) \land \operatorname{dist}\left(s, x, y\right) = 1)})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Coding/ResidueWordRedundancy.single_change_is_a_word` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The number x need not be below the product. The word of y agrees with the word of x at all positions except i. If a modulus is 0, every other modulus is 1, because it is coprime to 0, and no remainder can be changed.

This is Omega.Arithmetic.NatList.single_error_undetected, with the case of the product 0 added.

**Theorem 1.5 (Which remainders show that a sum leaves the range).**

$${(\forall s, A, \operatorname{pairwiseCoprime}\left(s\right) \Rightarrow \left({(\forall x, u, y, v, \left(\left(\left(\left(\left(x < \operatorname{prod}\left(s\right) \land u < \operatorname{prod}\left(s\right)\right) \land y < \operatorname{prod}\left(s\right)\right) \land v < \operatorname{prod}\left(s\right)\right) \land \operatorname{same}\left(\operatorname{select}\left(A, s\right), x, u\right)\right) \land \operatorname{same}\left(\operatorname{select}\left(A, s\right), y, v\right)\right) \Rightarrow \left(\operatorname{prod}\left(s\right) \le x + y \Leftrightarrow \operatorname{prod}\left(s\right) \le u + v\right))} \Leftrightarrow \operatorname{prod}\left(s\right) \le \operatorname{prod}\left(\operatorname{select}\left(A, s\right)\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Coding/ResidueWordRedundancy.overflow_is_readable_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The left side says that the selected remainders of the two summands determine whether their sum reaches the product. Since the product of selected entries is at most prod(s), the right side says for a positive product that the two products are equal. If a modulus is 0, both sides are true.

This is Omega.Arithmetic.NatList.overflow_readable_select_iff, with the case of the product 0 added.

**Theorem 1.6 (Two pairs of summands that a partial reading confuses).**

$${(\forall s, A, \operatorname{prod}\left(\operatorname{select}\left(A, s\right)\right) < \operatorname{prod}\left(s\right) \Rightarrow \left(\left(\operatorname{same}\left(\operatorname{select}\left(A, s\right), 0, \operatorname{prod}\left(\operatorname{select}\left(A, s\right)\right)\right) \land 0 + {(\operatorname{prod}\left(s\right) - \operatorname{prod}\left(\operatorname{select}\left(A, s\right)\right))} < \operatorname{prod}\left(s\right)\right) \land \operatorname{prod}\left(\operatorname{select}\left(A, s\right)\right) + {(\operatorname{prod}\left(s\right) - \operatorname{prod}\left(\operatorname{select}\left(A, s\right)\right))} = \operatorname{prod}\left(s\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Coding/ResidueWordRedundancy.partial_reading_misses_overflow` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The moduli need not be pairwise coprime. The numbers 0 and prod(select(A, s)) have the same selected remainders, the second summand is the same in both sums, and only the second sum reaches the product.

This is Omega.Arithmetic.NatList.partial_channels_miss_overflow.

## References

- Truth anchor: `D5/S3/Arith/Coding/ResidueWordRedundancy.blind_selections_and_distance`
- Truth anchor: `D5/S3/Arith/Coding/ResidueWordRedundancy.every_word_passes_iff`
- Truth anchor: `D5/S3/Arith/Coding/ResidueWordRedundancy.overflow_is_readable_iff`
- Truth anchor: `D5/S3/Arith/Coding/ResidueWordRedundancy.partial_reading_misses_overflow`
- Truth anchor: `D5/S3/Arith/Coding/ResidueWordRedundancy.selection_is_blind_iff`
- Truth anchor: `D5/S3/Arith/Coding/ResidueWordRedundancy.single_change_is_a_word`
