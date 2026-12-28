# The integers modulo a product of pairwise coprime moduli

## Abstract

For pairwise coprime moduli the integers modulo the product are the product of the residue rings; the integers that are one for a single modulus invert the map and are orthogonal idempotents.

The moduli are the entries of a finite list s of natural numbers with product prod(s). The product of the empty list is 1. The ring residue(m) has the integers as elements and congruence modulo m as equality. The ring channels(s) has families of integers as elements. Its operations act at every position, and two families are equal in it, written equal(s, a, b), when a(i) and b(i) are congruent modulo the entry of s at i, for every position i of the list.

The letters x and y stand for integers, a and e for families of integers, and i and j for positions, counted from 0 and below the number len(s) of entries. The map res sends an integer x to the family with the value x at every position, which reads the residue of x for every modulus. The statement congruent(m, x, y) says that m divides the difference of x and y, and solves(s, a, x) that x is congruent to a(i) modulo the entry at i, for every position i.

The family e consists of switches, written switches(s, e), when e(i) is congruent to 1 modulo the entry at i and to 0 modulo the entry at every other position, for every position i.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (The map to the residues is a ring isomorphism).**

$${(\forall s, \operatorname{pairwiseCoprime}\left(s\right) \Rightarrow \left(\left(\left(\left({(\forall x, y, \operatorname{congruent}\left(\operatorname{prod}\left(s\right), x, y\right) \Leftrightarrow \operatorname{equal}\left(s, \operatorname{res}\left(x\right), \operatorname{res}\left(y\right)\right))} \land {(\forall a, {(\exists x, \operatorname{equal}\left(s, \operatorname{res}\left(x\right), a\right))})}\right) \land \operatorname{equal}\left(s, \operatorname{res}\left(0\right), 0\right)\right) \land \operatorname{equal}\left(s, \operatorname{res}\left(1\right), 1\right)\right) \land {(\forall x, y, \left(\operatorname{equal}\left(s, \operatorname{res}\left(x + y\right), \operatorname{res}\left(x\right) + \operatorname{res}\left(y\right)\right) \land \operatorname{equal}\left(s, \operatorname{res}\left(x \cdot y\right), \operatorname{res}\left(x\right) \cdot \operatorname{res}\left(y\right)\right)\right) \land \operatorname{equal}\left(s, \operatorname{res}\left(-x\right), -\operatorname{res}\left(x\right)\right))}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/EuclideanDivision/ResidueChannelRing.channel_ring_isomorphism` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first clause says that the map is well defined and injective modulo the product, the second that it is surjective, and the rest that it preserves the ring structure. On the right, 0, 1 and the operations are those of channels(s). The Lean statement treats 0 and 1 in one clause about constants and the three operations in three separate clauses.

This is Omega.Arithmetic.NatList.crt_ring_isomorphism.

**Theorem 1.2 (Switches give the inverse map).**

$${(\forall s, \operatorname{pairwiseCoprime}\left(s\right) \Rightarrow \left({(\exists e, \operatorname{switches}\left(s, e\right))} \land {(\forall e, \operatorname{switches}\left(s, e\right) \Rightarrow {(\forall a, x, \operatorname{solves}\left(s, a, x\right) \Leftrightarrow \operatorname{congruent}\left(\operatorname{prod}\left(s\right), x, \operatorname{sum}\left(a, e, \operatorname{len}\left(s\right)\right)\right))})}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/EuclideanDivision/ResidueChannelRing.switches_invert_channels` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here sum(a, e, n) is the sum of a(i) e(i) over the positions i below n. The first clause gives switches for any pairwise coprime moduli, and the second computes from them an integer with prescribed residues.

The clauses are Omega.Arithmetic.NatList.crtSolve_switches and solves_iff_weightedSum.

**Theorem 1.3 (Switches are orthogonal idempotents with sum one).**

$${(\forall s, e, \left(\operatorname{pairwiseCoprime}\left(s\right) \land \operatorname{switches}\left(s, e\right)\right) \Rightarrow \left(\left({(\forall i, i < \operatorname{len}\left(s\right) \Rightarrow \operatorname{congruent}\left(\operatorname{prod}\left(s\right), \operatorname{e}\left(i\right)^{2}, \operatorname{e}\left(i\right)\right))} \land {(\forall i, j, \left(\left(i < \operatorname{len}\left(s\right) \land j < \operatorname{len}\left(s\right)\right) \land i \ne j\right) \Rightarrow \operatorname{congruent}\left(\operatorname{prod}\left(s\right), \operatorname{e}\left(i\right) \cdot \operatorname{e}\left(j\right), 0\right))}\right) \land \operatorname{congruent}\left(\operatorname{prod}\left(s\right), \operatorname{sum}\left(1, e, \operatorname{len}\left(s\right)\right), 1\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/EuclideanDivision/ResidueChannelRing.switches_are_orthogonal_idempotents` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All congruences are modulo the product. The square in the first clause is written e(i) e(i) in the Lean statement, and in the last clause 1 is the family with the value 1 at every position.

This is Omega.Arithmetic.NatList.switches_idempotent_orthogonal.

## References

- Truth anchor: `D5/S3/Arith/EuclideanDivision/ResidueChannelRing.channel_ring_isomorphism`
- Truth anchor: `D5/S3/Arith/EuclideanDivision/ResidueChannelRing.switches_are_orthogonal_idempotents`
- Truth anchor: `D5/S3/Arith/EuclideanDivision/ResidueChannelRing.switches_invert_channels`
