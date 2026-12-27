# Images of idempotent axiswise affine maps

## Abstract

Images of axiswise affine maps over an arbitrary ring, namely membership and inclusion for idempotent maps, the exact condition for a bijection with the coordinate flats, and the maps whose image is the image of an idempotent map.

A map P has a multiplier aᵢ and a shift bᵢ on every axis i and sends x to the point with the coordinates aᵢxᵢ + bᵢ. The coefficients lie in a ring whose product need not commute, and there may be infinitely many axes. The product (a, b) · (c, d) is the map with the multipliers aᵢcᵢ and the shifts aᵢdᵢ + bᵢ. A map is idempotent when P · P = P. The image im(P) is the set of all values of P.

The ring is given by its operations and a relation that plays the part of equality and up to which the laws hold. Maps are equal when their multipliers and their shifts are equal on every axis.

A coordinate flat is the set of all points with prescribed values on some of the axes. The prescribed axes are given by a function J from the axes to the Booleans. The word bijection means that the image of every idempotent map is a flat, that idempotent maps with the same image are equal, and that every flat is the image of an idempotent map.

The word choice(Ring) means that a choice of a ring element for every axis can be made on all axes at once.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (The image of an idempotent map).**

$${(\forall Q, Q \cdot Q = Q \Rightarrow \left({(\forall x, \operatorname{inImage}\left(Q, x\right) \Leftrightarrow \operatorname{act}\left(Q, x\right) = x)} \land {(\forall P, \operatorname{subset}\left(\operatorname{im}\left(P\right), \operatorname{im}\left(Q\right)\right) \Leftrightarrow Q \cdot P = P)}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/AxisAffineMaps/ImagesAndFlats.image_of_idempotent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In the second clause P need not be idempotent.

The clauses are Omega.AxisAffine.mem_range_act_iff and range_subset_iff.

**Theorem 1.2 (When images and flats correspond).**

$$bijection \Leftrightarrow {(\forall a, {(\forall i, a_{i} \cdot a_{i} = a_{i})} \Rightarrow {(\exists J, {(\forall i, \left(\operatorname{J}\left(i\right) \Rightarrow a_{i} = 0\right) \land \left(\left(\neg {(\operatorname{J}\left(i\right))}\right) \Rightarrow a_{i} = 1\right))})})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/AxisAffineMaps/ImagesAndFlats.image_bijection_iff_splitting` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On the right a runs through all families of idempotent ring elements, and J is a function to the Booleans. Nothing is assumed about the ring or the axes.

This is Omega.AxisAffine.range_bijOn_axis_flats_iff_marked.

**Theorem 1.3 (The criterion on the ring alone).**

$$\left({(\exists t, {(\forall a, \operatorname{t}\left(a\right) = true \Leftrightarrow a = 0)})} \Rightarrow \left(bijection \Leftrightarrow {(\forall e, e \cdot e = e \Rightarrow \left(e = 0 \lor e = 1\right))}\right)\right) \land \left(finitelyManyAxes \Rightarrow \left(bijection \Leftrightarrow {(\forall e, e \cdot e = e \Rightarrow \left(e = 0 \lor e = 1\right))}\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/AxisAffineMaps/ImagesAndFlats.image_bijection_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

There is at least one axis. In the first clause t is a Boolean test for zero in the ring, and the axes are arbitrary. In the second clause the ring is arbitrary, and the axes are numbered by the numbers below some n.

The clauses are Omega.AxisAffine.range_bijOn_axis_flats_iff with zeroOneMarked_of_test and with zeroOneMarked_of_axisChoice.

**Theorem 1.4 (When a map has the image of an idempotent map).**

$${(\forall P, \left(\left({(\exists E, E \cdot E = E \land \operatorname{im}\left(E\right) = \operatorname{im}\left(P\right))} \Leftrightarrow {(\exists x, {(\forall i, a_{i} \cdot x_{i} \cdot a_{i} = a_{i})})}\right) \land \left(\operatorname{choice}\left(Ring\right) \Rightarrow \left({(\exists E, E \cdot E = E \land \operatorname{im}\left(E\right) = \operatorname{im}\left(P\right))} \Leftrightarrow {(\forall i, {(\exists x, a_{i} \cdot x \cdot a_{i} = a_{i})})}\right)\right)\right) \land \left(finitelyManyAxes \Rightarrow \operatorname{choice}\left(Ring\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/AxisAffineMaps/ImagesAndFlats.idempotent_with_same_image_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The elements aᵢ are the multipliers of P. In the first clause x is a family, in the second one a single element that may depend on the axis.

The clauses are Omega.AxisAffine.exists_idempotent_range_iff and exists_idempotent_range_iff_axiswise and Omega.FiniteCount.HasNumbering.axisChoice.

## References

- Truth anchor: `D5/S3/Algebra/AxisAffineMaps/ImagesAndFlats.idempotent_with_same_image_iff`
- Truth anchor: `D5/S3/Algebra/AxisAffineMaps/ImagesAndFlats.image_bijection_iff`
- Truth anchor: `D5/S3/Algebra/AxisAffineMaps/ImagesAndFlats.image_bijection_iff_splitting`
- Truth anchor: `D5/S3/Algebra/AxisAffineMaps/ImagesAndFlats.image_of_idempotent`
