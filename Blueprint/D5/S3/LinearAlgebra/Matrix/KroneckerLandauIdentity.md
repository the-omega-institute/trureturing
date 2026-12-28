# Landau's identity over a commutative ring

## Abstract

Landau's identity for the square of a two-setting operator built from four matrix involutions, over every commutative ring.

The entries lie in any commutative ring: a type with operations and a congruence relation up to which the ring laws hold. The matrices A0 and A1 are square of size n, and B0 and B1 are square of size m. The Kronecker product is written tensor(M, N), I is the identity matrix, and commutator(M, N) is MN − NM.

The mathematics belongs to OmegaMath, and the theorem below applies its proof.

**Theorem 1.1 (The square of the two-setting operator).**

$${(\forall A0, A1, B0, B1, \left(\left(\left(A0^{2} = I \land A1^{2} = I\right) \land B0^{2} = I\right) \land B1^{2} = I\right) \Rightarrow {(\operatorname{tensor}\left(A0, B0 + B1\right) + \operatorname{tensor}\left(A1, B0 - B1\right))}^{2} = 4 \cdot \operatorname{tensor}\left(I, I\right) - \operatorname{tensor}\left(\operatorname{commutator}\left(A0, A1\right), \operatorname{commutator}\left(B0, B1\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/KroneckerLandauIdentity.landau_identity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The equation holds entry by entry. The matrices need not be self-adjoint, and the ring need not be ordered.

This is Omega.RangeMatrix.landau_identity.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Matrix/KroneckerLandauIdentity.landau_identity`
