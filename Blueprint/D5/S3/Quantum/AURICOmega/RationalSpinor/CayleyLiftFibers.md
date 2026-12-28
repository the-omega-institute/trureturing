# Image and fibers of the homogeneous Cayley lift

## Abstract

The homogeneous Cayley lift from nonzero integer quaternions to rational unit quaternions is surjective, sends every input with first coordinate zero to minus one, and otherwise separates rational rays.

For an integer quaternion q = (a, b, c, d) different from zero let s = b² + c² + d². The lift Phi(q) is the rational unit quaternion (a² − s, 2ab, 2ac, 2ad)/(a² + s). The first coordinate of q is written re(q).

A rational unit quaternion u is an integer quaternion (w, x, y, z) divided by a positive integer r with r² = w² + x² + y² + z². It need not be in lowest terms. Two nonzero integer quaternions a and b lie on one rational ray, written Ray(a, b), when k a = l b for some nonzero integers k and l.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (Every rational unit quaternion is a lift).**

$$\forall u \in RationalUnitQuaternions,\; \exists q \in IntegerQuaternions,\; \left(q \ne 0 \land \operatorname{Phi}\left(q\right) = u\right) \land \left({(\operatorname{r}\left(u\right) + \operatorname{w}\left(u\right) \ne 0 \land q = \operatorname{num}\left(u\right) + \operatorname{r}\left(u\right))} \lor {(u = -1 \land q = i)}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RationalSpinor/CayleyLiftFibers.cayley_lift_surjective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here num(u) = (w, x, y, z), and num(u) + r(u) is the quaternion (r + w, x, y, z). The unit i is (0, 1, 0, 0).

This is Omega.PythSpinor.phi_surjective.

**Theorem 1.2 (The fibers of the lift).**

$$\forall p \in NonzeroIntegerQuaternions,\; \left(\operatorname{re}\left(p\right) = 0 \Rightarrow \operatorname{Phi}\left(p\right) = -1\right) \land \left(\forall q \in NonzeroIntegerQuaternions,\; \operatorname{Phi}\left(p\right) = \operatorname{Phi}\left(q\right) \Leftrightarrow \left(\operatorname{Ray}\left(p, q\right) \lor {(\operatorname{re}\left(p\right) = 0 \land \operatorname{re}\left(q\right) = 0)}\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RationalSpinor/CayleyLiftFibers.cayley_lift_fibers` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The inputs with first coordinate zero form one fiber, which consists of infinitely many rays. Every other fiber is a single ray.

The clauses are Omega.PythSpinor.phi_equator and phi_equivalent_iff.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/RationalSpinor/CayleyLiftFibers.cayley_lift_fibers`
- Truth anchor: `D5/S3/Quantum/AURICOmega/RationalSpinor/CayleyLiftFibers.cayley_lift_surjective`
