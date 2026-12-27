# Idempotent elements and the idempotent maps through a point

## Abstract

Over a ring with central idempotent elements these elements form a Boolean algebra, and the idempotent axiswise affine maps fixing a given point correspond to the families of them, with composition as meet and sums of images as join.

A map P has a multiplier aᵢ and a shift bᵢ on every axis i and sends x to the point with the coordinates aᵢxᵢ + bᵢ. The coefficients lie in a ring whose product need not commute, and there may be infinitely many axes. The product (a, b) · (c, d) is the map with the multipliers aᵢcᵢ and the shifts aᵢdᵢ + bᵢ. A map is idempotent when P · P = P. The image im(P) is the set of all values of P.

The idempotent elements of the ring are assumed to commute with every element. In a commutative ring this always holds. The join of e and f is e + f − ef.

For a point c and a family e of ring elements, through(c, e) is the map with the multipliers eᵢ and the shifts (1 − eᵢ)cᵢ. Products, joins and complements of families are taken on each axis.

The ring is given by its operations and a relation that plays the part of equality and up to which the laws hold. Maps are equal when their multipliers and their shifts are equal on every axis.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (Idempotent elements form a Boolean algebra).**

$${(\forall e, f, g, \left(e \cdot e = e \land f \cdot f = f\right) \Rightarrow \left(\left(\left(\left(\left(\left(\left(\left(\left(\left(\left(\left(\left(0 \cdot 0 = 0 \land 1 \cdot 1 = 1\right) \land 0 \cdot e = 0\right) \land e \cdot 1 = e\right) \land {(e \cdot f)} \cdot {(e \cdot f)} = e \cdot f\right) \land \operatorname{join}\left(e, f\right) \cdot \operatorname{join}\left(e, f\right) = \operatorname{join}\left(e, f\right)\right) \land \left(1 - e\right) \cdot \left(1 - e\right) = 1 - e\right) \land \left(\left(e \cdot f = e \land f \cdot e = f\right) \Rightarrow e = f\right)\right) \land \left(\left(e \cdot f = e \land f \cdot g = f\right) \Rightarrow e \cdot g = e\right)\right) \land \left(g \cdot {(e \cdot f)} = g \Leftrightarrow \left(g \cdot e = g \land g \cdot f = g\right)\right)\right) \land \left(\operatorname{join}\left(e, f\right) \cdot g = \operatorname{join}\left(e, f\right) \Leftrightarrow \left(e \cdot g = e \land f \cdot g = f\right)\right)\right) \land e \cdot \operatorname{join}\left(f, g\right) = \operatorname{join}\left(e \cdot f, e \cdot g\right)\right) \land e \cdot \left(1 - e\right) = 0\right) \land \operatorname{join}\left(e, 1 - e\right) = 1\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/AxisAffineMaps/MapsThroughPoint.idempotent_elements_boolean` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The order is ef = e. The clauses say in turn that 0 and 1 are idempotent, that 0 is the least and 1 the greatest element, that the three operations stay among the idempotent elements, that the order is antisymmetric and transitive, that ef is the greatest lower bound and the join the least upper bound, that the meet distributes over the join, and that 1 − e is the complement. The element g is arbitrary.

This combines Omega.RingOps.Laws.idempotents_boolean with the ring laws for zero and one.

**Theorem 1.2 (Idempotent maps that fix a point).**

$${(\forall c, \left(\left({(\forall e, e \cdot e = e \Rightarrow \left(\operatorname{through}\left(c, e\right) \cdot \operatorname{through}\left(c, e\right) = \operatorname{through}\left(c, e\right) \land \operatorname{act}\left(\operatorname{through}\left(c, e\right), c\right) = c\right))} \land {(\forall e, f, \operatorname{through}\left(c, e\right) = \operatorname{through}\left(c, f\right) \Leftrightarrow e = f)}\right) \land {(\forall P, \left(P \cdot P = P \land \operatorname{act}\left(P, c\right) = c\right) \Rightarrow {(\exists e, e \cdot e = e \land \operatorname{through}\left(c, e\right) = P)})}\right) \land {(\forall e, f, \left(e \cdot e = e \land f \cdot f = f\right) \Rightarrow \left(\left(\left(\left(\operatorname{through}\left(c, e \cdot f\right) = \operatorname{through}\left(c, e\right) \cdot \operatorname{through}\left(c, f\right) \land \operatorname{through}\left(c, 1 - e\right) = \operatorname{map}\left(1 - e, e \cdot c\right)\right) \land \left(e \cdot f = e \Leftrightarrow \operatorname{subset}\left(\operatorname{im}\left(\operatorname{through}\left(c, e\right)\right), \operatorname{im}\left(\operatorname{through}\left(c, f\right)\right)\right)\right)\right) \land \operatorname{im}\left(\operatorname{through}\left(c, e \cdot f\right)\right) = \operatorname{intersection}\left(\operatorname{im}\left(\operatorname{through}\left(c, e\right)\right), \operatorname{im}\left(\operatorname{through}\left(c, f\right)\right)\right)\right) \land {(\forall z, \operatorname{inImage}\left(\operatorname{through}\left(c, \operatorname{join}\left(e, f\right)\right), z\right) \Leftrightarrow {(\exists x, y, \left(\operatorname{inImage}\left(\operatorname{through}\left(c, e\right), x\right) \land \operatorname{inImage}\left(\operatorname{through}\left(c, f\right), y\right)\right) \land z = x + y - c)})}\right))})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/AxisAffineMaps/MapsThroughPoint.maps_through_point_boolean` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here e and f are families with one element on each axis. The last clause describes the image of the join. The theorem also states that ef, the join and 1 − e are again families of idempotent elements.

This is Omega.AxisAffine.through_boolean.

## References

- Truth anchor: `D5/S3/Algebra/AxisAffineMaps/MapsThroughPoint.idempotent_elements_boolean`
- Truth anchor: `D5/S3/Algebra/AxisAffineMaps/MapsThroughPoint.maps_through_point_boolean`
