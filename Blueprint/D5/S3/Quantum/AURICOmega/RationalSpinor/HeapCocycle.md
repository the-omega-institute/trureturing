# Composition of left factors

## Abstract

The left factors of rational unit quaternions compose with an exact signed cancellation of the middle point.

A spinor is an integer quaternion with a positive integer radius whose square is its squared norm. It represents the rational unit quaternion obtained by dividing by the radius and need not be in lowest terms. The product multiplies quaternions and radii, and the conjugate keeps the radius. Two spinors are equal here when they represent the same unit quaternion, so a spinor and its antipode are different.

The left factor from p to q is q conj(p). The mathematics belongs to OmegaMath, and the theorem below applies its proof.

**Theorem 1.1 (The middle spinor cancels).**

$$\forall p \in Spinors, q \in Spinors, t \in Spinors,\; {(t \cdot {\overline{q}})} \cdot {(q \cdot {\overline{p}})} = t \cdot {\overline{p}}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RationalSpinor/HeapCocycle.left_factor_cocycle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The three spinors are arbitrary and may coincide. The later factor stands on the left.

This is Omega.PythSpinor.left_factor_cocycle. On integer numerators the left side is the squared norm of q times t conj(p), and the radii of the two sides differ by the same factor because the squared norm of q is the square of its radius.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/RationalSpinor/HeapCocycle.left_factor_cocycle`
