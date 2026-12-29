# The splitting of the integer quaternions modulo five

## Abstract

An explicit ring homomorphism sends the integer quaternions onto the two by two matrices over the field with five elements, with the classes modulo five as fibres.

An integer quaternion w + xi + yj + zk has four integer coordinates. The matrix split(q) has the rows (w + 2x, y + 2z) and (2z - y, w - 2x), and its entries are residues modulo 5. The square of 2 is -1 modulo 5. The zero matrix is O, and the identity matrix is I.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (The splitting is a ring homomorphism).**

$$\left(\left({(\forall p, q, \operatorname{split}\left(p + q\right) = \operatorname{split}\left(p\right) + \operatorname{split}\left(q\right))} \land {(\forall p, q, \operatorname{split}\left(p \cdot q\right) = \operatorname{split}\left(p\right) \cdot \operatorname{split}\left(q\right))}\right) \land \operatorname{split}\left(0\right) = O\right) \land \operatorname{split}\left(1\right) = I$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Hurwitz/SplittingModFive.splitting_ring_homomorphism` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The product on the left is the Hamilton product, and the product on the right is the matrix product. The integer matrices before reduction do not multiply exactly, and their defect is divisible by 5.

This combines Omega.Hurwitz.FreeGroup.quaternionSplit5_add, quaternionSplit5_mul, quaternionSplit5_zero and quaternionSplit5_one.

**Theorem 1.2 (The splitting is surjective with the classes modulo five as fibres).**

$$\left({(\forall A, \operatorname{split}\left(\operatorname{preimage}\left(A\right)\right) = A)} \land {(\forall p, q, \operatorname{split}\left(p\right) = \operatorname{split}\left(q\right) \Leftrightarrow {(\exists k, p = q + 5 \cdot k)})}\right) \land {(\forall q, \operatorname{split}\left(q\right) = O \Leftrightarrow \operatorname{divisible}\left(q\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Hurwitz/SplittingModFive.splitting_surjective_fibres` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The quaternion preimage(A) is given by an explicit formula in the entries of A. The quaternion k is an integer quaternion, and divisible(q) says that all four coordinates of q are divisible by 5.

Together with the homomorphism laws, this makes the ring of integer quaternions modulo 5 isomorphic to the ring of two by two matrices over the field with five elements.

This combines Omega.Hurwitz.FreeGroup.quaternionSplit5_preimage, quaternionSplit5_eq_iff and quaternionSplit5_eq_zero_iff.

**Theorem 1.3 (Norm, trace and conjugate).**

$${(\forall q, \left(\operatorname{det}\left(\operatorname{split}\left(q\right)\right) = \operatorname{residue}\left(\operatorname{norm}\left(q\right)\right) \land \operatorname{trace}\left(\operatorname{split}\left(q\right)\right) = \operatorname{residue}\left(2 \cdot \operatorname{scalar}\left(q\right)\right)\right) \land \operatorname{split}\left(\operatorname{conj}\left(q\right)\right) = \operatorname{adj}\left(\operatorname{split}\left(q\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Hurwitz/SplittingModFive.splitting_norm_trace_conjugate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The squared norm of q is norm(q), its coordinate w is scalar(q), and residue(n) is the class of the integer n modulo 5. The matrix adj(A) is the adjugate of A.

This combines Omega.Hurwitz.FreeGroup.quaternionSplit5_det, quaternionSplit5_trace and quaternionSplit5_conj.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Hurwitz/SplittingModFive.splitting_norm_trace_conjugate`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Hurwitz/SplittingModFive.splitting_ring_homomorphism`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Hurwitz/SplittingModFive.splitting_surjective_fibres`
