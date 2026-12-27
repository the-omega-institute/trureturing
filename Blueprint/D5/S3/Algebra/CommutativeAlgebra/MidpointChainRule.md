# The midpoint chain rule for polynomials of degree at most two

## Abstract

Over any commutative ring, the difference of a polynomial of degree at most two in any number of coordinates equals its derivative at the midpoint applied to the step, and for the cube of a coordinate four times the defect is the cube of the step.

A coordinate polynomial is an expression built from constants of a commutative ring and from coordinates by sums and products. The coordinates may be indexed by any type, and the degree is the one read off from the expression. The derivative of F at a point m applied to a vector h is formed by the sum rule and the product rule.

A commutative ring is given here by operations and a congruence relation that plays the part of equality and up to which the ring laws hold. For the integers this relation is equality, and for exact finite ratios it is equality of value.

The points m, s and x satisfy m + m = s + x in every coordinate, so m is a midpoint of the start s and the end x. The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (The finite difference is the derivative at the midpoint).**

$$\forall F \in Polynomials,\; \forall m \in Points, s \in Points, x \in Points,\; \left(\operatorname{degree}\left(F\right) \le 2 \land m + m = s + x\right) \Rightarrow F\left(x\right) - F\left(s\right) = \operatorname{derivative}\left(F, m, x - s\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CommutativeAlgebra/MidpointChainRule.midpoint_chain_rule` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here derivative(F, m, h) is the derivative of F at m applied to h. The theorem needs no element one half in the ring.

This is Omega.Calculus.CoordinatePolynomial.midpoint_chain_rule.

**Theorem 1.2 (The defect for the cube of a coordinate).**

$$\forall i \in Indices,\; \forall m \in Points, s \in Points, x \in Points,\; m + m = s + x \Rightarrow 4 \cdot {({(\left(cube_{i}\right)\left(x\right) - \left(cube_{i}\right)\left(s\right))} - \operatorname{derivative}\left(cube_{i}, m, x - s\right))} = {(x_{i} - s_{i})}^{3}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CommutativeAlgebra/MidpointChainRule.midpoint_cube_defect` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The polynomial with index i is the cube of the coordinate with this index. No element one half is needed, and in a ring with one half the defect itself is a quarter of the cube of the step. The defect is not zero for a rational step different from zero, so the bound two on the degree cannot be raised.

This is Omega.Calculus.CoordinatePolynomial.four_mul_cube_defect.

## References

- Truth anchor: `D5/S3/Algebra/CommutativeAlgebra/MidpointChainRule.midpoint_chain_rule`
- Truth anchor: `D5/S3/Algebra/CommutativeAlgebra/MidpointChainRule.midpoint_cube_defect`
