# Commuting idempotent axiswise affine maps

## Abstract

Two idempotent axiswise affine maps over an arbitrary ring commute exactly when their multipliers commute and their images meet, and four statements about all idempotent maps each hold exactly when idempotent ring elements are central; two different elements e and f with e f = f and f e = e give two idempotent maps with the same image that do not commute.

A map P has a multiplier aᵢ and a shift bᵢ on every axis i and sends x to the point with the coordinates aᵢxᵢ + bᵢ. The coefficients lie in a ring whose product need not commute, and there may be infinitely many axes. The product (a, b) · (c, d) is the map with the multipliers aᵢcᵢ and the shifts aᵢdᵢ + bᵢ. A map is idempotent when P · P = P. The multiplier of P on the axis i is also written a(P, i). The image im(P) is the set of all values of P. The word meets(P, Q) means that the two images have a common point.

The ring is given by its operations and a relation that plays the part of equality and up to which the laws hold. Maps are equal when their multipliers and their shifts are equal on every axis.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (When two idempotent maps commute).**

$${(\forall P, Q, \left(P \cdot P = P \land Q \cdot Q = Q\right) \Rightarrow \left(\left(P \cdot Q = Q \cdot P \Leftrightarrow \left({(\forall i, \operatorname{a}\left(P, i\right) \cdot \operatorname{a}\left(Q, i\right) = \operatorname{a}\left(Q, i\right) \cdot \operatorname{a}\left(P, i\right))} \land \operatorname{meets}\left(P, Q\right)\right)\right) \land \left({(\forall i, \operatorname{a}\left(P, i\right) \cdot \operatorname{a}\left(Q, i\right) = \operatorname{a}\left(Q, i\right) \cdot \operatorname{a}\left(P, i\right))} \Rightarrow \left(\operatorname{meets}\left(P, Q\right) \Leftrightarrow \operatorname{im}\left(P \cdot Q\right) = \operatorname{intersection}\left(\operatorname{im}\left(P\right), \operatorname{im}\left(Q\right)\right)\right)\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/AxisAffineMaps/CommutingMaps.commute_iff_images_meet` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first clause does not assume that the multipliers commute.

The clauses are Omega.AxisAffine.commute_iff and meets_iff_range_comp.

**Theorem 1.2 (Four statements equivalent to central idempotents).**

$$\left(\left(\left({(\forall e, r, e \cdot e = e \Rightarrow e \cdot r = r \cdot e)} \Leftrightarrow {(\forall P, Q, \left(P \cdot P = P \land Q \cdot Q = Q\right) \Rightarrow \left(\operatorname{im}\left(P\right) = \operatorname{im}\left(Q\right) \Rightarrow P = Q\right))}\right) \land \left({(\forall e, r, e \cdot e = e \Rightarrow e \cdot r = r \cdot e)} \Leftrightarrow {(\forall P, Q, \left(P \cdot P = P \land Q \cdot Q = Q\right) \Rightarrow \left(\operatorname{meets}\left(P, Q\right) \Rightarrow P \cdot Q = Q \cdot P\right))}\right)\right) \land \left({(\forall e, r, e \cdot e = e \Rightarrow e \cdot r = r \cdot e)} \Leftrightarrow {(\forall P, Q, \left(P \cdot P = P \land Q \cdot Q = Q\right) \Rightarrow {(P \cdot Q)} \cdot {(P \cdot Q)} = P \cdot Q)}\right)\right) \land \left({(\forall e, r, e \cdot e = e \Rightarrow e \cdot r = r \cdot e)} \Leftrightarrow {(\forall P, Q, \left(P \cdot P = P \land Q \cdot Q = Q\right) \Rightarrow {(P \cdot Q)} \cdot P = P \cdot Q)}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/AxisAffineMaps/CommutingMaps.central_idempotents_equivalences` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

There is at least one axis. The left side of each equivalence says that every idempotent ring element commutes with every element.

This is Omega.AxisAffine.central_idempotents_tfae.

**Theorem 1.3 (Two maps with one image that do not commute).**

$${(\forall e, f, \left(\left(e \cdot f = f \land f \cdot e = e\right) \land e \ne f\right) \Rightarrow \left(\left(\left(\left(\operatorname{scale}\left(e\right) \cdot \operatorname{scale}\left(e\right) = \operatorname{scale}\left(e\right) \land \operatorname{scale}\left(f\right) \cdot \operatorname{scale}\left(f\right) = \operatorname{scale}\left(f\right)\right) \land \operatorname{im}\left(\operatorname{scale}\left(e\right)\right) = \operatorname{im}\left(\operatorname{scale}\left(f\right)\right)\right) \land \operatorname{im}\left(\operatorname{scale}\left(e\right) \cdot \operatorname{scale}\left(f\right)\right) = \operatorname{intersection}\left(\operatorname{im}\left(\operatorname{scale}\left(e\right)\right), \operatorname{im}\left(\operatorname{scale}\left(f\right)\right)\right)\right) \land \operatorname{scale}\left(e\right) \cdot \operatorname{scale}\left(f\right) \ne \operatorname{scale}\left(f\right) \cdot \operatorname{scale}\left(e\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/AxisAffineMaps/CommutingMaps.same_image_without_commuting` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

There is at least one axis, and scale(e) multiplies every coordinate by e. So the image condition alone does not imply that two idempotent maps commute.

This is Omega.AxisAffine.same_image_not_commuting.

## References

- Truth anchor: `D5/S3/Algebra/AxisAffineMaps/CommutingMaps.central_idempotents_equivalences`
- Truth anchor: `D5/S3/Algebra/AxisAffineMaps/CommutingMaps.commute_iff_images_meet`
- Truth anchor: `D5/S3/Algebra/AxisAffineMaps/CommutingMaps.same_image_without_commuting`
