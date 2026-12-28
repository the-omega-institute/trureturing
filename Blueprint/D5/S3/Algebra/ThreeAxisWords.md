# Words of axiswise affine maps over the field with four elements

## Abstract

The monoid of axiswise affine maps on three axes over the field with four elements, its codes, and absorption of idempotent words.

A vector has three coordinates in the field with four elements, and sums and products of vectors are computed on each axis separately. A word P is a pair (a, b) of vectors, the multiplier and the shift, and acts by act(P, x) = a x + b. The product of (a, b) and (c, d) is the word (a c, a d + b). The word unit has the multiplier one, with the coordinates 1, 1 and 1, and the shift 0.

The code of a vector is x₁ + 4 x₂ + 16 x₃ in the codes 0, 1, 2 and 3 of its coordinates, and the code of the word (a, b) is 64 code(a) + code(b).

The mathematics belongs to OmegaMath, and the theorems below apply its proofs. The module on axiswise affine idempotents treats an arbitrary ring and an arbitrary set of axes over Mathlib.

**Theorem 1.1 (The product of words is the composition of their actions).**

$$\left(\left(\left({(\forall P, Q, x, \operatorname{act}\left(P \cdot Q, x\right) = \operatorname{act}\left(P, \operatorname{act}\left(Q, x\right)\right))} \land {(\forall x, \operatorname{act}\left(unit, x\right) = x)}\right) \land {(\forall P, Q, R, {(P \cdot Q)} \cdot R = P \cdot {(Q \cdot R)})}\right) \land {(\forall P, unit \cdot P = P)}\right) \land {(\forall P, P \cdot unit = P)}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/ThreeAxisWords.monoid_of_actions` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The product applies the right word first.

This combines act_comp, act_unit, comp_assoc, unit_comp and comp_unit of Omega.ClosedWord.Word.

**Theorem 1.2 (Two values determine a word).**

$${(\forall P, \operatorname{act}\left(P, 0\right) = \operatorname{shift}\left(P\right) \land \operatorname{act}\left(P, one\right) + \operatorname{act}\left(P, 0\right) = \operatorname{multiplier}\left(P\right))} \land {(\forall P, Q, P = Q \Leftrightarrow \left(\operatorname{act}\left(P, 0\right) = \operatorname{act}\left(Q, 0\right) \land \operatorname{act}\left(P, one\right) = \operatorname{act}\left(Q, one\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/ThreeAxisWords.word_determined_by_two_values` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In particular, two words with the same action are equal.

This combines act_zero, act_one_add_act_zero and eq_iff_act_zero_one of Omega.ClosedWord.Word.

**Theorem 1.3 (Words are the numbers below 4096).**

$$\left({(\forall P, Q, \operatorname{code}\left(P\right) = \operatorname{code}\left(Q\right) \Leftrightarrow P = Q)} \land {(\forall n, {(\exists P, \operatorname{code}\left(P\right) = n)} \Leftrightarrow n < 4096)}\right) \land \operatorname{code}\left(unit\right) = 1344$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/ThreeAxisWords.codes_below_4096` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The number 1344 is 64 · 21, and 21 is the code of the vector one.

This combines code_eq_iff, exists_code_iff and code_unit of Omega.ClosedWord.Word.

**Theorem 1.4 (Absorption of idempotent words).**

$${(\forall P, Q, \left(P \cdot P = P \land Q \cdot Q = Q\right) \Rightarrow \left(P \cdot Q = P \Leftrightarrow {(\forall i, \operatorname{keeps}\left(P, i\right) \Rightarrow \operatorname{keeps}\left(Q, i\right))}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/ThreeAxisWords.idempotent_absorption_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The statement keeps(P, i) says that the multiplier of P is 1 on the axis i. An idempotent word keeps every value on such an axis, and on every other axis it sends all values to one constant.

This is Omega.ClosedWord.Word.comp_eq_left_iff_keeps.

## References

- Truth anchor: `D5/S3/Algebra/ThreeAxisWords.codes_below_4096`
- Truth anchor: `D5/S3/Algebra/ThreeAxisWords.idempotent_absorption_iff`
- Truth anchor: `D5/S3/Algebra/ThreeAxisWords.monoid_of_actions`
- Truth anchor: `D5/S3/Algebra/ThreeAxisWords.word_determined_by_two_values`
