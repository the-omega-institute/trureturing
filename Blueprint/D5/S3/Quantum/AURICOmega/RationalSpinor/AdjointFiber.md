# Fibers of the rational adjoint action

## Abstract

Two nonzero integer quaternions rotate the first two axes identically exactly when they span the same rational ray.

Let a be a quaternion with integer coordinates, not all zero. Its adjoint rotation Ad(a) sends a rational vector v, read as a quaternion with real part zero, to a v conj(a) divided by the squared norm of a. The vectors of the first two axes are e = (1, 0, 0) and f = (0, 1, 0). Rational vectors are compared after clearing their positive denominators.

The mathematics belongs to OmegaMath, and the theorem below applies its proof. The module D5/S3/Quantum/AURICOmega/OmegaCayleyRotation states that a nonzero integer factor leaves the rotation unchanged. The theorem here contains the converse, and two axes suffice for it.

**Theorem 1.1 (Two axes determine an integer quaternion up to its rational ray).**

$$\forall a \in IntegerQuaternions, b \in IntegerQuaternions,\; \left(a \ne 0 \land b \ne 0\right) \Rightarrow \left({(\operatorname{Ad}\left(a, e\right) = \operatorname{Ad}\left(b, e\right) \land \operatorname{Ad}\left(a, f\right) = \operatorname{Ad}\left(b, f\right))} \Leftrightarrow \left(\exists k \in \mathbb{Z}, l \in \mathbb{Z},\; \left(k \ne 0 \land l \ne 0\right) \land k \cdot a = l \cdot b\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RationalSpinor/AdjointFiber.adjoint_two_axes_iff_ray_equiv` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The right side is the relation RayEquiv of OmegaMath. The integers k and l may have either sign, so a and its negative give the same rotation. Neither quaternion has to have norm one or a square norm.

This is Omega.Geometry.Cayley3D.ad_two_axes_iff_ray_equiv. If the two images agree, the product conj(a) b commutes with both axes, so its three imaginary coordinates vanish and it is a nonzero integer. The converse holds because a nonzero integer factor cancels in the rotation.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/RationalSpinor/AdjointFiber.adjoint_two_axes_iff_ray_equiv`
