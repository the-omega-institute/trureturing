# The equality case of the Cauchy–Schwarz inequality

## Abstract

Equality holds in the Cauchy-Schwarz inequality for finite rational vectors exactly when all two by two minors vanish, equivalently when the vectors are linearly dependent.

The vectors u and v have the same finite number of rational entries, which may be zero, and are given as one sequence of pairs. The number dot(u, v) is the sum of the products of their entries. Rational numbers are exact finite ratios compared by value. The positions i < j run over all pairs with the first before the second.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (Equality by minors).**

$${(\forall u, v, \operatorname{dot}\left(u, v\right)^{2} = \operatorname{dot}\left(u, u\right) \cdot \operatorname{dot}\left(v, v\right) \Leftrightarrow {(\forall i < j, u_{i} \cdot v_{j} = u_{j} \cdot v_{i})})}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/CauchySchwarzEquality.equality_iff_minors_vanish` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

This is Omega.LagrangeSchur.rational_cauchy_schwarz_eq_iff.

**Theorem 1.2 (Equality by linear dependence).**

$${(\forall u, v, \operatorname{dot}\left(u, v\right)^{2} = \operatorname{dot}\left(u, u\right) \cdot \operatorname{dot}\left(v, v\right) \Leftrightarrow {(\exists s, t, \left(\neg {(s = 0 \land t = 0)}\right) \land {(\forall i, s \cdot u_{i} = t \cdot v_{i})})})}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/CauchySchwarzEquality.equality_iff_dependent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The multipliers s and t are rational. This covers the case in which one of the vectors is zero.

This is Omega.LagrangeSchur.rational_cauchy_schwarz_eq_iff_dependent.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Matrix/CauchySchwarzEquality.equality_iff_dependent`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/CauchySchwarzEquality.equality_iff_minors_vanish`
