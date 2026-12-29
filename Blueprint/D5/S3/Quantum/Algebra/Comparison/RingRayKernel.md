# The kernel of circle orbits of quaternions over a commutative ring

## Abstract

Over any commutative ring, twice the kernel of the circle orbits of quaternions is the product of the norms plus the dot product of the Hopf images, and the kernel is the squared modulus of the pairing of two complex spinors and the trace of the product of their projections.

A commutative ring is given here by operations and a congruence relation that plays the part of equality and up to which the ring laws hold. For the integers this relation is equality, and for exact finite ratios it is equality of value. No element of the ring has to be invertible, the number two included, and −1 may be a square.

A quaternion x = x₀ + x₁i + x₂j + x₃k has four coordinates in the ring, |x|² is the sum of their squares and x·y is the dot product. The kernel is K(x, y) = (x·y)² + (x·yi)². The Hopf image is hopf(x) = x i conj(x).

Complex numbers are pairs of ring elements with i² = −1. The spinor of x is the pair spin(x) = (x₀ + x₁i, −x₂ + x₃i). The pairing ⟨x, y⟩ of two spinors is linear in one argument and conjugate linear in the other, and proj(x) is the two by two matrix of the spinor of x times its conjugate transpose, before any division by the squared norm. The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (Twice the kernel in terms of the Hopf images).**

$$\forall x \in Quaternions, y \in Quaternions,\; \left(\operatorname{re}\left(\operatorname{hopf}\left(x\right)\right) = 0 \land \left|\operatorname{hopf}\left(x\right)\right|^{2} = {(\left|x\right|^{2})}^{2}\right) \land 2 \cdot \operatorname{K}\left(x, y\right) = \left|x\right|^{2} \cdot \left|y\right|^{2} + \operatorname{dot}\left(\operatorname{hopf}\left(x\right), \operatorname{hopf}\left(y\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/Comparison/RingRayKernel.two_ray_kernel_eq_hopf` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If two is invertible and both quaternions have norm one, the kernel is one half of 1 plus the dot product of the Hopf images.

The clauses are Omega.RingQuaternion.hopf_pure, normSq_hopf and two_mul_rayKernel.

**Theorem 1.2 (The kernel in terms of spinors and projections).**

$$\forall x \in Quaternions, y \in Quaternions,\; \left|\operatorname{pairing}\left(\operatorname{spin}\left(x\right), \operatorname{spin}\left(y\right)\right)\right|^{2} = \operatorname{K}\left(x, y\right) \land \operatorname{tr}\left(\operatorname{proj}\left(x\right) \cdot \operatorname{proj}\left(y\right)\right) = \operatorname{K}\left(x, y\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/Comparison/RingRayKernel.ray_kernel_eq_spinor_pairing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The trace is a complex number with imaginary part zero.

The clauses are Omega.RingQuaternion.normSq_pairing_spinor and trace_projection_mul.

**Theorem 1.3 (The projection of a spinor).**

$$\forall x \in Quaternions,\; \left(\left(\operatorname{spin}\left(x \cdot i\right) = i \cdot \operatorname{spin}\left(x\right) \land \operatorname{proj}\left(x\right)^{H} = \operatorname{proj}\left(x\right)\right) \land \operatorname{tr}\left(\operatorname{proj}\left(x\right)\right) = \left|x\right|^{2}\right) \land \operatorname{proj}\left(x\right)^{2} = \left|x\right|^{2} \cdot \operatorname{proj}\left(x\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/Comparison/RingRayKernel.spinor_projection_laws` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exponent H stands for the conjugate transpose. For a quaternion of norm one the matrix proj(x) is a projection of trace one.

The clauses are Omega.RingQuaternion.spinor_mul_unitI and projection_spinor.

## References

- Truth anchor: `D5/S3/Quantum/Algebra/Comparison/RingRayKernel.ray_kernel_eq_spinor_pairing`
- Truth anchor: `D5/S3/Quantum/Algebra/Comparison/RingRayKernel.spinor_projection_laws`
- Truth anchor: `D5/S3/Quantum/Algebra/Comparison/RingRayKernel.two_ray_kernel_eq_hopf`
