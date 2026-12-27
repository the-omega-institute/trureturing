# The integers modulo 2730 in five residues

## Abstract

The integers modulo 2730 are the product of the residue rings modulo 2, 3, 5, 7 and 13, with the inverse 1365 a + 910 b + 546 c + 1170 d + 1470 e.

The list s consists of the moduli 2, 3, 5, 7 and 13, at the positions 0 to 4. Its product is 2730. The ring residue(m) has the integers as elements and congruence modulo m as equality. The ring channels(s) has families of integers as elements. Its operations act at every position, and two families are equal in it, written equal(a, b), when they are congruent at each of the five positions for the modulus there.

The letters x and y stand for integers and a stands for a family of integers. The map res sends x to the family with the value x at every position. The statement congruent(m, x, y) says that m divides the difference of x and y, and residues(a, x) that x is congruent to a(0), a(1), a(2), a(3) and a(4) modulo 2, 3, 5, 7 and 13. The integers e(0) to e(4) are 1365, 910, 546, 1170 and 1470.

These statements apply the general theorems about pairwise coprime moduli to one list.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (Five residues determine an integer modulo 2730).**

$$\left(\left(\left({(\forall x, y, \operatorname{congruent}\left(2730, x, y\right) \Leftrightarrow \operatorname{equal}\left(\operatorname{res}\left(x\right), \operatorname{res}\left(y\right)\right))} \land {(\forall a, {(\exists x, \operatorname{equal}\left(\operatorname{res}\left(x\right), a\right))})}\right) \land \operatorname{equal}\left(\operatorname{res}\left(0\right), 0\right)\right) \land \operatorname{equal}\left(\operatorname{res}\left(1\right), 1\right)\right) \land {(\forall x, y, \left(\operatorname{equal}\left(\operatorname{res}\left(x + y\right), \operatorname{res}\left(x\right) + \operatorname{res}\left(y\right)\right) \land \operatorname{equal}\left(\operatorname{res}\left(x \cdot y\right), \operatorname{res}\left(x\right) \cdot \operatorname{res}\left(y\right)\right)\right) \land \operatorname{equal}\left(\operatorname{res}\left(-x\right), -\operatorname{res}\left(x\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/EuclideanDivision/FiveResidueChannels.five_channel_ring_isomorphism` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The Lean statement treats 0 and 1 in one clause about constants and the three operations in three separate clauses.

This is Omega.Arithmetic.FiveChannels.ring_isomorphism.

**Theorem 1.2 (The integer with five given residues).**

$${(\forall a, x, \operatorname{residues}\left(a, x\right) \Leftrightarrow \operatorname{congruent}\left(2730, x, 1365 \cdot \operatorname{a}\left(0\right) + 910 \cdot \operatorname{a}\left(1\right) + 546 \cdot \operatorname{a}\left(2\right) + 1170 \cdot \operatorname{a}\left(3\right) + 1470 \cdot \operatorname{a}\left(4\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/EuclideanDivision/FiveResidueChannels.residues_iff_combination` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The residues may be any integers and need not lie between 0 and the modulus.

This is Omega.Arithmetic.FiveChannels.residues_iff_combine.

**Theorem 1.3 (Five orthogonal idempotents modulo 2730).**

$$\left({(\forall i, i < 5 \Rightarrow \operatorname{congruent}\left(2730, \operatorname{e}\left(i\right)^{2}, \operatorname{e}\left(i\right)\right))} \land {(\forall i, j, \left(\left(i < 5 \land j < 5\right) \land i \ne j\right) \Rightarrow \operatorname{congruent}\left(2730, \operatorname{e}\left(i\right) \cdot \operatorname{e}\left(j\right), 0\right))}\right) \land \operatorname{congruent}\left(2730, 1365 + 910 + 546 + 1170 + 1470, 1\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/EuclideanDivision/FiveResidueChannels.five_switches_are_orthogonal_idempotents` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The letters i and j stand for natural numbers. The sum of the five integers is 5461 = 2 · 2730 + 1.

This is Omega.Arithmetic.FiveChannels.switches_idempotent.

## References

- Truth anchor: `D5/S3/Arith/EuclideanDivision/FiveResidueChannels.five_channel_ring_isomorphism`
- Truth anchor: `D5/S3/Arith/EuclideanDivision/FiveResidueChannels.five_switches_are_orthogonal_idempotents`
- Truth anchor: `D5/S3/Arith/EuclideanDivision/FiveResidueChannels.residues_iff_combination`
