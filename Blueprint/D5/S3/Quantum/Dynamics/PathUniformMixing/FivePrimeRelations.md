# Rows and columns at modulus five times a prime

## Abstract

The integer relations at modulus five times a prime have a basis of folded row and column indicators.

Take p prime with p > 5 and let q = 5p. The path indices are the integers from 1 through floor(q/2). A row fixes a positive folded residue modulo p. A column fixes either of the two positive folded residues modulo five. CRT(5, p, a, b) denotes the least nonnegative lift with residues a modulo five and b modulo p.

**Definition 1.1 (Row pivot).**

$$\forall p \in \mathbb{N},\; \left(\operatorname{Prime}\left(p\right) \land 5 < p\right) \Rightarrow \left(\forall r \in \operatorname{PathIndex}\left(p\right),\; \operatorname{rowPivot}\left(p, r\right) = \operatorname{foldedResidue}\left(5 \cdot p, \operatorname{CRT}\left(5, p, 0, r\right)\right)\right)$$

*Formalization.* `D5/S3/Quantum/Dynamics/PathUniformMixing/FivePrimeRelations.rowPivot` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Take the CRT residue (0, r) modulo (5, p) and choose its representative modulo simultaneous negation in the lower half.

**Definition 1.2 (Column pivot).**

$$\forall p \in \mathbb{N},\; \left(\operatorname{Prime}\left(p\right) \land 5 < p\right) \Rightarrow \left(\forall s \in \operatorname{PathIndex}\left(5\right),\; \operatorname{columnPivot}\left(p, s\right) = \operatorname{foldedResidue}\left(5 \cdot p, \operatorname{CRT}\left(5, p, s, 0\right)\right)\right)$$

*Formalization.* `D5/S3/Quantum/Dynamics/PathUniformMixing/FivePrimeRelations.columnPivot` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Take the CRT residue (s, 0) modulo (5, p) and choose its representative modulo simultaneous negation in the lower half.

**Theorem 1.3 (Private pivots).**

$$\forall p \in \mathbb{N},\; \left(\operatorname{Prime}\left(p\right) \land 5 < p\right) \Rightarrow \left(\left(\forall r \in \operatorname{PathIndex}\left(p\right),\; \forall i \in \operatorname{PathIndex}\left(5 \cdot p\right),\; i = \operatorname{rowPivot}\left(p, r\right) \Leftrightarrow \left(\operatorname{foldedResidue}\left(5, i\right) = 0 \land \operatorname{foldedResidue}\left(p, i\right) = r\right)\right) \land \left(\forall s \in \operatorname{PathIndex}\left(5\right),\; \forall i \in \operatorname{PathIndex}\left(5 \cdot p\right),\; i = \operatorname{columnPivot}\left(p, s\right) \Leftrightarrow \left(\operatorname{foldedResidue}\left(5, i\right) = s \land \operatorname{foldedResidue}\left(p, i\right) = 0\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PathUniformMixing/FivePrimeRelations.private_pivots` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A fixed positive folded residue allows either sign of a nonzero CRT coordinate. If the other CRT coordinate is zero, the two possible lifts differ by simultaneous negation and give one path index.

**Theorem 1.4 (Exact integer relations).**

$$\forall p \in \mathbb{N},\; \left(\operatorname{Prime}\left(p\right) \land 5 < p\right) \Rightarrow \left(\forall c \in \operatorname{PathIndex}\left(5 \cdot p\right) \to \mathbb{Z},\; \sum_{i \in \operatorname{PathIndex}\left(5 \cdot p\right)} c\left(i\right) \cdot \operatorname{frequency}\left(5 \cdot p, i\right) = 0 \Leftrightarrow \left(\exists w \in (\operatorname{PathIndex}\left(p\right) \to \mathbb{Z}) \times (\operatorname{PathIndex}\left(5\right) \to \mathbb{Z}),\; \left(\forall i \in \operatorname{PathIndex}\left(5 \cdot p\right),\; c\left(i\right) = \sum_{r \in \operatorname{PathIndex}\left(p\right)} \left(w_{1}\right)\left(r\right) \cdot \mathbf{1}_{r = \operatorname{foldedResidue}\left(p, i\right)} + \sum_{s \in \operatorname{PathIndex}\left(5\right)} \left(w_{2}\right)\left(s\right) \cdot \mathbf{1}_{s = \operatorname{foldedResidue}\left(5, i\right)}\right) \land \left(\forall v \in (\operatorname{PathIndex}\left(p\right) \to \mathbb{Z}) \times (\operatorname{PathIndex}\left(5\right) \to \mathbb{Z}),\; \left(\forall i \in \operatorname{PathIndex}\left(5 \cdot p\right),\; c\left(i\right) = \sum_{r \in \operatorname{PathIndex}\left(p\right)} \left(v_{1}\right)\left(r\right) \cdot \mathbf{1}_{r = \operatorname{foldedResidue}\left(p, i\right)} + \sum_{s \in \operatorname{PathIndex}\left(5\right)} \left(v_{2}\right)\left(s\right) \cdot \mathbf{1}_{s = \operatorname{foldedResidue}\left(5, i\right)}\right) \Rightarrow v = w\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PathUniformMixing/FivePrimeRelations.sum_frequencies_eq_zero_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Put each integer coefficient at exponents i and q − i in a rational polynomial, with zero at the origin. Its evaluation at the primitive q-th root exp(2πi/q) is the real frequency sum viewed in the complex numbers. Cyclotomic divisibility and the identity Φq(X)(X⁵ − 1)(Xᵖ − 1) = (Xᑫ − 1)(X − 1) give a zero mixed difference for the cyclic coefficients. The shifts by p and five generate their respective CRT axes. Every coefficient therefore equals the sum of its two axis coefficients. Reflection folds each axis, and the origin contributes zero. Conversely the axis-sum form gives zero mixed difference. Evaluation at the primitive root then gives zero because both multipliers are nonzero there. Evaluating at each private pivot recovers its integer weight, which proves independence and uniqueness.

**Theorem 1.5 (Block cardinalities).**

$$\forall p \in \mathbb{N},\; \left(\operatorname{Prime}\left(p\right) \land 5 < p\right) \Rightarrow \left(\forall r \in \operatorname{PathIndex}\left(p\right),\; \forall s \in \operatorname{PathIndex}\left(5\right),\; \operatorname{card}\left(\{i \in \operatorname{PathIndex}\left(5 \cdot p\right) \mid \operatorname{foldedResidue}\left(p, i\right) = r\}\right) = 5 \land \left(\operatorname{card}\left(\{i \in \operatorname{PathIndex}\left(5 \cdot p\right) \mid \operatorname{foldedResidue}\left(5, i\right) = s\}\right) = p \land \operatorname{card}\left(\{i \in \operatorname{PathIndex}\left(5 \cdot p\right) \mid \operatorname{foldedResidue}\left(p, i\right) = r \land \operatorname{foldedResidue}\left(5, i\right) = s\}\right) = 2\right)\right)$$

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
