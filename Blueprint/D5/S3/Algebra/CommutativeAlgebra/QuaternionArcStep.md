# The second-order arc step of a quaternion

## Abstract

Modulo the cube of the increment, the second-order arc step of a quaternion along a pure direction has norm one exactly when its start has norm one, and it is the only solution of the Cayley equation with half the direction.

Quaternions have coordinates in a commutative ring that contains one half, for example in the rational numbers. The increment η satisfies η³ = 0, and a jet quaternion has four coordinates of the form a₀ + a₁η + a₂η². All equations below are therefore equations modulo η³.

A commutative ring is given here by operations and a congruence relation that plays the part of equality and up to which the ring laws hold. For the integers this relation is equality, and for exact finite ratios it is equality of value.

A quaternion v is pure when its real part re(v) is zero. The arc step from s in the direction v is s times 1 + ηv − η²|v|²/2, where |v|² is the sum of the squares of the coordinates. The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (The arc step has norm one exactly for starts of norm one).**

$$\forall s \in Quaternions, v \in Quaternions,\; \operatorname{re}\left(v\right) = 0 \Rightarrow \left({(s \cdot {(1 + eta \cdot v - \frac{eta^{2} \cdot \left|v\right|^{2}}{2})})} \cdot {\overline{s \cdot {(1 + eta \cdot v - \frac{eta^{2} \cdot \left|v\right|^{2}}{2})}}} = 1 \Leftrightarrow \left|s\right|^{2} = 1\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CommutativeAlgebra/QuaternionArcStep.arc_step_norm_one_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The left equation is an equation of jet quaternions, so it contains the coefficients of η and η² as well.

This is Omega.Calculus.ArcMicrostep.arc_step_unit_iff.

**Theorem 1.2 (The arc step solves the Cayley equation).**

$$\forall v \in Quaternions,\; \operatorname{re}\left(v\right) = 0 \Rightarrow \left(\left(\left(\forall q \in JetQuaternions,\; q \cdot {(1 - \frac{eta \cdot v}{2})} = 1 + \frac{eta \cdot v}{2} \Leftrightarrow q = {(1 + eta \cdot v - \frac{eta^{2} \cdot \left|v\right|^{2}}{2})}\right) \land {(1 - \frac{eta \cdot v}{2})} \cdot {(1 + eta \cdot v - \frac{eta^{2} \cdot \left|v\right|^{2}}{2})} = 1 + \frac{eta \cdot v}{2}\right) \land \left(\exists t \in JetQuaternions,\; {(1 - \frac{eta \cdot v}{2})} \cdot t = 1 \land t \cdot {(1 - \frac{eta \cdot v}{2})} = 1\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CommutativeAlgebra/QuaternionArcStep.arc_step_cayley_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The factor 1 − ηv/2 has a two-sided inverse modulo η³, and the quotient of 1 + ηv/2 by it is the same on both sides.

The clauses are Omega.Calculus.ArcMicrostep.arc_unique, arc_cayley and line_inverse.

## References

- Truth anchor: `D5/S3/Algebra/CommutativeAlgebra/QuaternionArcStep.arc_step_cayley_iff`
- Truth anchor: `D5/S3/Algebra/CommutativeAlgebra/QuaternionArcStep.arc_step_norm_one_iff`
