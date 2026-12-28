# Two-sided multiplications and the signed fidelity

## Abstract

Two-sided multiplication by rational unit quaternions preserves the signed fidelity, and two pairs of rational unit quaternions have equal signed fidelity exactly when a two-sided multiplication by integer quaternions with square norm product carries one to the other after scaling.

A rational unit quaternion is an integer quaternion divided by a positive integer whose square is its squared norm. The signed fidelity of two rational unit quaternions x and y is signed(x, y) = (1 + x·y)/2, where the dot is the Euclidean dot product of the four coordinates. The squared norm of an integer quaternion p is |p|².

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (Two-sided multiplication preserves the signed fidelity).**

$$\forall p \in RationalUnitQuaternions, q \in RationalUnitQuaternions, x \in RationalUnitQuaternions, y \in RationalUnitQuaternions,\; \operatorname{signed}\left(p \cdot x \cdot q, p \cdot y \cdot q\right) = \operatorname{signed}\left(x, y\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RationalSpinor/TwoSidedMotion.kappa_spin_two_sided_invariant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

This is Omega.PythSpinor.kappa_spin_mul_mul.

**Theorem 1.2 (Equal fidelity means that a two-sided multiplication exists).**

$$\forall x \in RationalUnitQuaternions, y \in RationalUnitQuaternions, u \in RationalUnitQuaternions, v \in RationalUnitQuaternions,\; \operatorname{signed}\left(x, y\right) = \operatorname{signed}\left(u, v\right) \Leftrightarrow \left(\exists p \in IntegerQuaternions, q \in IntegerQuaternions,\; \exists c \in \mathbb{Z},\; \left(\left(c \ne 0 \land \left|p\right|^{2} \cdot \left|q\right|^{2} = c^{2}\right) \land \frac{p \cdot x \cdot q}{c} = u\right) \land \frac{p \cdot y \cdot q}{c} = v\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RationalSpinor/TwoSidedMotion.kappa_spin_eq_iff_motion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The product of the two squared norms is a square, and the single squared norms need not be squares. The theorem does not say that p and q can be chosen as rational unit quaternions.

This is Omega.PythSpinor.kappa_spin_equivalent_iff_exists_motion.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/RationalSpinor/TwoSidedMotion.kappa_spin_eq_iff_motion`
- Truth anchor: `D5/S3/Quantum/AURICOmega/RationalSpinor/TwoSidedMotion.kappa_spin_two_sided_invariant`
