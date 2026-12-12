# Rows and columns at modulus five times a prime

## Abstract

For every odd prime p distinct from five, the integer frequency relations at modulus 5p have a basis of folded row and column indicators.

Take a prime p distinct from five and let q = 5p. The pivot definitions and uniqueness apply also at p = 2. The frequency relation and block counts assume p is odd, so they apply in particular at q = 15. The path indices are the integers from 1 through floor(q/2). A row fixes a positive folded residue modulo p. A column fixes either of the two positive folded residues modulo five. CRT(5, p, a, b) denotes the least nonnegative lift with residues a modulo five and b modulo p.

The classical theorem of Rédei, de Bruijn and Schoenberg identifies the kernel of evaluation from the integer group ring of a finite cyclic group at a primitive root. The sums over the subgroups of prime order generate that kernel as an ideal. At q = 5p their translates give the row and column sums before folding. See Lam and Leung, Theorem 2.2 (`D5/L/Algebra/lamleung2000vanishing`).

**Definition 1.1 (Row pivot).**

$$\forall p \in \mathbb{N},\; \left(\operatorname{Prime}\left(p\right) \land p \ne 5\right) \Rightarrow \left(\forall r \in \operatorname{PathIndex}\left(p\right),\; \operatorname{rowPivot}\left(p, r\right) = \operatorname{foldedResidue}\left(5 \cdot p, \operatorname{CRT}\left(5, p, 0, r\right)\right)\right)$$

*Formalization.* `D5/S3/Quantum/Dynamics/PathUniformMixing/FivePrimeRelations.rowPivot` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Take the CRT residue (0, r) modulo (5, p) and choose its representative modulo simultaneous negation in the lower half.

**Definition 1.2 (Column pivot).**

$$\forall p \in \mathbb{N},\; \left(\operatorname{Prime}\left(p\right) \land p \ne 5\right) \Rightarrow \left(\forall s \in \operatorname{PathIndex}\left(5\right),\; \operatorname{columnPivot}\left(p, s\right) = \operatorname{foldedResidue}\left(5 \cdot p, \operatorname{CRT}\left(5, p, s, 0\right)\right)\right)$$

*Formalization.* `D5/S3/Quantum/Dynamics/PathUniformMixing/FivePrimeRelations.columnPivot` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Take the CRT residue (s, 0) modulo (5, p) and choose its representative modulo simultaneous negation in the lower half.

**Theorem 1.3 (Private pivots).**

$$\forall p \in \mathbb{N},\; \left(\operatorname{Prime}\left(p\right) \land p \ne 5\right) \Rightarrow \left(\left(\forall r \in \operatorname{PathIndex}\left(p\right),\; \forall i \in \operatorname{PathIndex}\left(5 \cdot p\right),\; i = \operatorname{rowPivot}\left(p, r\right) \Leftrightarrow \left(\operatorname{foldedResidue}\left(5, i\right) = 0 \land \operatorname{foldedResidue}\left(p, i\right) = r\right)\right) \land \left(\forall s \in \operatorname{PathIndex}\left(5\right),\; \forall i \in \operatorname{PathIndex}\left(5 \cdot p\right),\; i = \operatorname{columnPivot}\left(p, s\right) \Leftrightarrow \left(\operatorname{foldedResidue}\left(5, i\right) = s \land \operatorname{foldedResidue}\left(p, i\right) = 0\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PathUniformMixing/FivePrimeRelations.private_pivots` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On either CRT axis, the zero coordinate and the nonzero coordinate taken up to sign determine one path index. At p = 2 the positive row residue 1 is self-negative modulo two. Its CRT lift is 5 modulo 10, which is fixed by negation and gives the row pivot at index 5.

**Theorem 1.4 (Exact integer relations).**

$$\forall p \in \mathbb{N},\; \left(\operatorname{Prime}\left(p\right) \land \left(\operatorname{Odd}\left(p\right) \land p \ne 5\right)\right) \Rightarrow \left(\forall c \in \operatorname{PathIndex}\left(5 \cdot p\right) \to \mathbb{Z},\; \sum_{i \in \operatorname{PathIndex}\left(5 \cdot p\right)} c\left(i\right) \cdot \operatorname{frequency}\left(5 \cdot p, i\right) = 0 \Leftrightarrow \left(\exists w \in (\operatorname{PathIndex}\left(p\right) \to \mathbb{Z}) \times (\operatorname{PathIndex}\left(5\right) \to \mathbb{Z}),\; \left(\forall i \in \operatorname{PathIndex}\left(5 \cdot p\right),\; c\left(i\right) = \sum_{r \in \operatorname{PathIndex}\left(p\right)} \left(w_{1}\right)\left(r\right) \cdot \mathbf{1}_{r = \operatorname{foldedResidue}\left(p, i\right)} + \sum_{s \in \operatorname{PathIndex}\left(5\right)} \left(w_{2}\right)\left(s\right) \cdot \mathbf{1}_{s = \operatorname{foldedResidue}\left(5, i\right)}\right) \land \left(\forall v \in (\operatorname{PathIndex}\left(p\right) \to \mathbb{Z}) \times (\operatorname{PathIndex}\left(5\right) \to \mathbb{Z}),\; \left(\forall i \in \operatorname{PathIndex}\left(5 \cdot p\right),\; c\left(i\right) = \sum_{r \in \operatorname{PathIndex}\left(p\right)} \left(v_{1}\right)\left(r\right) \cdot \mathbf{1}_{r = \operatorname{foldedResidue}\left(p, i\right)} + \sum_{s \in \operatorname{PathIndex}\left(5\right)} \left(v_{2}\right)\left(s\right) \cdot \mathbf{1}_{s = \operatorname{foldedResidue}\left(5, i\right)}\right) \Rightarrow v = w\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PathUniformMixing/FivePrimeRelations.sum_frequencies_eq_zero_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* T. Y. Lam and K. H. Leung (2000). *On Vanishing Sums of Roots of Unity*. DOI: [10.1006/jabr.1999.8089](https://doi.org/10.1006/jabr.1999.8089). URL: <https://arxiv.org/abs/math/9511209>.

*Commentary.*

The symmetric polynomial puts c(i) at exponents i and q − i, with coefficient zero at the origin. Its evaluation at the primitive q-th root exp(2πi/q) is the real frequency sum viewed in the complex numbers. Cyclotomic divisibility and the identity Φq(X)(X⁵ − 1)(Xᵖ − 1) = (Xᑫ − 1)(X − 1) give a zero mixed difference for the cyclic coefficient array f. The shifts by p and five generate their respective CRT axes, giving f(a, b) = f(a, 0) + f(0, b) because f(0, 0) = 0. Reflection identifies the two signs on each axis. The row weight is f(0, r), and the column weight is f(s, 0). Each weight is an integer coefficient of c at its private pivot, where all the other indicators vanish. Conversely, the axis-sum form gives zero mixed difference, and both multipliers are nonzero at the primitive root, so evaluation gives zero. The private pivot evaluations prove uniqueness and give a basis for the folded integer relation lattice.

**Theorem 1.5 (Block cardinalities).**

$$\forall p \in \mathbb{N},\; \left(\operatorname{Prime}\left(p\right) \land \left(\operatorname{Odd}\left(p\right) \land p \ne 5\right)\right) \Rightarrow \left(\forall r \in \operatorname{PathIndex}\left(p\right),\; \forall s \in \operatorname{PathIndex}\left(5\right),\; \operatorname{card}\left(\{i \in \operatorname{PathIndex}\left(5 \cdot p\right) \mid \operatorname{foldedResidue}\left(p, i\right) = r\}\right) = 5 \land \left(\operatorname{card}\left(\{i \in \operatorname{PathIndex}\left(5 \cdot p\right) \mid \operatorname{foldedResidue}\left(5, i\right) = s\}\right) = p \land \operatorname{card}\left(\{i \in \operatorname{PathIndex}\left(5 \cdot p\right) \mid \operatorname{foldedResidue}\left(p, i\right) = r \land \operatorname{foldedResidue}\left(5, i\right) = s\}\right) = 2\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PathUniformMixing/FivePrimeRelations.block_cardinalities` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The folded-block count gives five indices in a row and p in a column. At an intersection, fix the positive sign of the nonzero row residue. The positive and negative signs of the column residue then give distinct CRT lifts modulo simultaneous negation and exhaust the intersection.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/FivePrimeRelations.block_cardinalities`
- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/FivePrimeRelations.columnPivot`
- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/FivePrimeRelations.private_pivots`
- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/FivePrimeRelations.rowPivot`
- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/FivePrimeRelations.sum_frequencies_eq_zero_iff`
- Dependency: [D5/S3/Quantum/Dynamics/PathUniformMixing/PrimePowerRelations](PrimePowerRelations.md)
