# Kimberling–Moses Conjectures 14–16

## Abstract

The three conjectured signed differences hold at every index of the corresponding complementary sequences.

**Definition 1.1 (Increasing complementary solutions).**

Lean statement: `D5/S1/Recurrence/KimberlingMosesConjectures14To16.Solution`

*Formalization.* `D5/S1/Recurrence/KimberlingMosesConjectures14To16.Solution` (`✓ std3`).

*Citation.* Clark Kimberling and Peter J. C. Moses (2021). *Complementary Equations with Advanced Subscripts*. URL: <https://cs.uwaterloo.ca/journals/JIS/VOL24/Kimberling/kimb23.pdf#page=12>.

*Commentary.*

For a natural number c and functions a and b from the natural numbers to the natural numbers, Solution(c, a, b) requires a and b to increase strictly, take only positive values, have disjoint ranges, and together cover every positive integer. It also requires b(0) = 1 and a(n) = b(2n) + b(4n) + c for every natural index n, including zero. The offsets in the two equations of each conjecture are fixed.

In each block from 7q + 1 through 7q + 7, the first sequence takes position d(q), while its complement lists the other six entries in order. The unshifted pair uses d(q) = 2 when 3 divides q and d(q) = 3 otherwise, recovering Theorem 3. The positive offsets 2, 3 and 5 use positions 4, 5, and either 7 or 6, respectively. The last position is 7 exactly when 3 divides q.

Dividing 2n and 4n by six gives remainder pair (0, 0), (2, 4), or (4, 2). For (0, 0) the quotient sum is n and neither entry skips the omitted position. For the other pairs the quotient sum is n − 1, and the number of skips for offsets 0, 2, 3 and 5 is respectively 2, 1, 1 and 0. This verifies each recurrence for all n. At a first disagreement between solutions, their ordered complements agree below the smaller proposed entry. Both summands lie below it, so the equations give the same entry. Thus the constructed pair is unique for each of the four offsets.

**Theorem 1.2 (Conjecture 14).**

$$\forall a \in (\mathbb{N} \to \mathbb{N}), b \in (\mathbb{N} \to \mathbb{N}), ahat \in (\mathbb{N} \to \mathbb{N}), bhat \in (\mathbb{N} \to \mathbb{N}), n \in \mathbb{N},\; (\operatorname{Solution}\left(0, a, b\right) \land \operatorname{Solution}\left(2, ahat, bhat\right)) \Rightarrow (ahat\left(n\right): \mathbb{Z}) - (a\left(n\right): \mathbb{Z}) = \operatorname{if} (\operatorname{mod}\left(n, 3\right) = 0) \operatorname{then} 2 \operatorname{else} 1$$

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/KimberlingMosesConjectures14To16.conjecture14` (`✓ std3`). ∎

*Resolves.* `Problems/kimberling-moses-conjecture-14` (proved) by `D5/S1/Recurrence/KimberlingMosesConjectures14To16.conjecture14`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"kimberling-moses-conjecture-14","declaration_gid":"D5/S1/Recurrence/KimberlingMosesConjectures14To16.conjecture14","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Clark Kimberling and Peter J. C. Moses (2021). *Complementary Equations with Advanced Subscripts*. URL: <https://cs.uwaterloo.ca/journals/JIS/VOL24/Kimberling/kimb23.pdf#page=12>.

*Commentary.*

For comparison offset 2, the signed difference is 2 at multiples of three and 1 on both other residue classes. Both sequence values are cast to integers before subtraction.

**Theorem 1.3 (Conjecture 15).**

$$\forall a \in (\mathbb{N} \to \mathbb{N}), b \in (\mathbb{N} \to \mathbb{N}), ahat \in (\mathbb{N} \to \mathbb{N}), bhat \in (\mathbb{N} \to \mathbb{N}), n \in \mathbb{N},\; (\operatorname{Solution}\left(0, a, b\right) \land \operatorname{Solution}\left(3, ahat, bhat\right)) \Rightarrow (ahat\left(n\right): \mathbb{Z}) - (a\left(n\right): \mathbb{Z}) = \operatorname{if} (\operatorname{mod}\left(n, 3\right) = 0) \operatorname{then} 3 \operatorname{else} 2$$

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/KimberlingMosesConjectures14To16.conjecture15` (`✓ std3`). ∎

*Resolves.* `Problems/kimberling-moses-conjecture-15` (proved) by `D5/S1/Recurrence/KimberlingMosesConjectures14To16.conjecture15`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"kimberling-moses-conjecture-15","declaration_gid":"D5/S1/Recurrence/KimberlingMosesConjectures14To16.conjecture15","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Clark Kimberling and Peter J. C. Moses (2021). *Complementary Equations with Advanced Subscripts*. URL: <https://cs.uwaterloo.ca/journals/JIS/VOL24/Kimberling/kimb23.pdf#page=12>.

*Commentary.*

For comparison offset 3, the signed difference is 3 at multiples of three and 2 on both other residue classes. Both sequence values are cast to integers before subtraction.

**Theorem 1.4 (Conjecture 16).**

$$\forall a \in (\mathbb{N} \to \mathbb{N}), b \in (\mathbb{N} \to \mathbb{N}), ahat \in (\mathbb{N} \to \mathbb{N}), bhat \in (\mathbb{N} \to \mathbb{N}), n \in \mathbb{N},\; (\operatorname{Solution}\left(0, a, b\right) \land \operatorname{Solution}\left(5, ahat, bhat\right)) \Rightarrow (ahat\left(n\right): \mathbb{Z}) - (a\left(n\right): \mathbb{Z}) = \operatorname{if} (\operatorname{mod}\left(n, 3\right) = 0) \operatorname{then} 5 \operatorname{else} 3$$

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/KimberlingMosesConjectures14To16.conjecture16` (`✓ std3`). ∎

*Resolves.* `Problems/kimberling-moses-conjecture-16` (proved) by `D5/S1/Recurrence/KimberlingMosesConjectures14To16.conjecture16`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"kimberling-moses-conjecture-16","declaration_gid":"D5/S1/Recurrence/KimberlingMosesConjectures14To16.conjecture16","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Clark Kimberling and Peter J. C. Moses (2021). *Complementary Equations with Advanced Subscripts*. URL: <https://cs.uwaterloo.ca/journals/JIS/VOL24/Kimberling/kimb23.pdf#page=12>.

*Commentary.*

For comparison offset 5, the signed difference is 5 at multiples of three and 3 on both other residue classes. Both sequence values are cast to integers before subtraction.

## References

- Truth anchor: `D5/S1/Recurrence/KimberlingMosesConjectures14To16.Solution`
- Truth anchor: `D5/S1/Recurrence/KimberlingMosesConjectures14To16.conjecture14`
- Truth anchor: `D5/S1/Recurrence/KimberlingMosesConjectures14To16.conjecture15`
- Truth anchor: `D5/S1/Recurrence/KimberlingMosesConjectures14To16.conjecture16`
