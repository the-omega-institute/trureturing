# Idempotent axiswise affine maps over an arbitrary ring

## Abstract

Composition of axiswise affine maps over an arbitrary ring, the criterion for such a map to equal its own square, and the rings over which these maps only keep or pin axes.

A map P has a multiplier aᵢ and a shift bᵢ on every axis i and sends x to the point with the coordinates aᵢxᵢ + bᵢ. The coefficients lie in a ring whose product need not commute, and there may be infinitely many axes. The product (a, b) · (c, d) is the map with the multipliers aᵢcᵢ and the shifts aᵢdᵢ + bᵢ. A map is idempotent when P · P = P. The multiplier and the shift of P on the axis i are also written a(P, i) and b(P, i).

The ring is given by its operations and a relation that plays the part of equality and up to which the laws hold. Maps are equal when their multipliers and their shifts are equal on every axis.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (The product is the composite of the actions).**

$$\left({(\forall P, Q, x, \operatorname{act}\left(P \cdot Q, x\right) = \operatorname{act}\left(P, \operatorname{act}\left(Q, x\right)\right))} \land {(\forall P, Q, R, {(P \cdot Q)} \cdot R = P \cdot {(Q \cdot R)})}\right) \land {(\forall P, Q, P = Q \Leftrightarrow {(\forall x, \operatorname{act}\left(P, x\right) = \operatorname{act}\left(Q, x\right))})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/AxisAffineMaps/IdempotentCriterion.composition_of_actions` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The right factor acts first. The last clause says that a map is determined by its values.

The clauses are Omega.AxisAffine.act_comp, comp_assoc and same_iff_act.

**Theorem 1.2 (When a map is idempotent).**

$${(\forall P, P \cdot P = P \Leftrightarrow {(\forall i, \operatorname{a}\left(P, i\right) \cdot \operatorname{a}\left(P, i\right) = \operatorname{a}\left(P, i\right) \land \operatorname{a}\left(P, i\right) \cdot \operatorname{b}\left(P, i\right) = 0)})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/AxisAffineMaps/IdempotentCriterion.idempotent_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The condition is checked on each axis separately.

This is Omega.AxisAffine.idempotent_iff.

**Theorem 1.3 (When every idempotent map keeps or pins each axis).**

$${(\forall P, P \cdot P = P \Leftrightarrow {(\forall i, \left(\operatorname{a}\left(P, i\right) = 1 \land \operatorname{b}\left(P, i\right) = 0\right) \lor \operatorname{a}\left(P, i\right) = 0)})} \Leftrightarrow {(\forall e, e \cdot e = e \Rightarrow \left(e = 0 \lor e = 1\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/AxisAffineMaps/IdempotentCriterion.keep_or_pin_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

There is at least one axis. An axis with the multiplier one and the shift zero is kept, and an axis with the multiplier zero is pinned to its shift.

This is Omega.AxisAffine.keep_or_pin_iff.

## References

- Truth anchor: `D5/S3/Algebra/AxisAffineMaps/IdempotentCriterion.composition_of_actions`
- Truth anchor: `D5/S3/Algebra/AxisAffineMaps/IdempotentCriterion.idempotent_iff`
- Truth anchor: `D5/S3/Algebra/AxisAffineMaps/IdempotentCriterion.keep_or_pin_iff`
