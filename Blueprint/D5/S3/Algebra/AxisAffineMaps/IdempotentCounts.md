# The number of idempotent axiswise affine maps

## Abstract

Idempotent axiswise affine maps over a ring whose only idempotents are zero and one: their form, their number by kept axes, and the total that characterizes such rings.

An axiswise affine map has a multiplier a(i) and a shift b(i) on every axis i and sends the point x to a(i) x(i) + b(i) on this axis. The scalars are the elements of a ring K that need not be commutative. Equality of scalars is a relation that comes with the operations of the ring, and maps and points are equal when they are equal on every axis. A map is idempotent when it equals its composite with itself.

For a set S of axes and scalars b(i), the map keep(S, b) keeps the axes in S and sends every other axis i to b(i). A set of axes is a Boolean function. The statement onlyTrivialIdempotents(K) says that every scalar with e e = e is 0 or 1, and count(P) = n says that exactly n objects have the property P. The letter I stands for the set of axes. The statement booleanChoice(I) says that nonempty conditions on a Boolean, one for every axis, are met by one Boolean function on the axes. In the last two theorems the axes are finite in number, with a Boolean equality test, and n is their number.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (Every idempotent map keeps some axes and pins the others).**

$$\left(\operatorname{booleanChoice}\left(I\right) \land \left(0 \ne 1 \land \operatorname{onlyTrivialIdempotents}\left(K\right)\right)\right) \Rightarrow \left(\left(\left({(\forall S, b, \operatorname{idempotent}\left(\operatorname{keep}\left(S, b\right)\right))} \land {(\forall P, \operatorname{idempotent}\left(P\right) \Rightarrow {(\exists S, P = \operatorname{keep}\left(S, \operatorname{shift}\left(P\right)\right))})}\right) \land {(\forall S, T, b, c, \operatorname{keep}\left(S, b\right) = \operatorname{keep}\left(T, c\right) \Leftrightarrow \left(S = T \land {(\forall i, \left(\neg \operatorname{mem}\left(i, S\right)\right) \Rightarrow \operatorname{b}\left(i\right) = \operatorname{c}\left(i\right))}\right))}\right) \land {(\forall S, b, r, \operatorname{axesWithMultiplierOne}\left(\operatorname{keep}\left(S, b\right)\right) = r \Leftrightarrow \operatorname{size}\left(S\right) = r)}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/AxisAffineMaps/IdempotentCounts.kept_axes_and_pinned_values` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The ring and the set of axes may be infinite. The condition booleanChoice(I) holds for every finite set of axes and is used only in the second clause. The choice of the kept axes and of the values on the other axes determines the map, and every idempotent map arises in this way.

This is Omega.AxisAffine.idempotents_are_kept_axes_and_pins, applied on every single axis.

**Theorem 1.2 (The number of idempotent maps that keep r axes).**

$$\left(\left(0 \ne 1 \land \operatorname{onlyTrivialIdempotents}\left(K\right)\right) \land \operatorname{size}\left(K\right) = k\right) \Rightarrow {(\forall r, \operatorname{count}\left(\operatorname{idempotentWithMultiplierOneOn}\left(r\right)\right) = \operatorname{binomial}\left(n, r\right) \cdot k^{{(n - r)}})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/AxisAffineMaps/IdempotentCounts.count_by_kept_axes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The property idempotentWithMultiplierOneOn(r) says that the map is idempotent and that its multiplier is 1 on exactly r axes. For r above n the binomial coefficient is 0, so the truncated difference in the exponent does not matter.

This is Omega.AxisAffine.card_idempotents_of_rank.

**Theorem 1.3 (The total number characterizes the ring).**

$$\left(0 < n \land \operatorname{size}\left(K\right) = k\right) \Rightarrow \left(\operatorname{count}\left(idempotent\right) = {(1 + k)}^{n} \Leftrightarrow \left(0 \ne 1 \land \operatorname{onlyTrivialIdempotents}\left(K\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/AxisAffineMaps/IdempotentCounts.total_count_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Over the integers modulo 6 there are four idempotent scalars, and the total number is different. Without any axis there is one map, whatever the ring is.

This is Omega.AxisAffine.card_idempotents_eq_iff.

## References

- Truth anchor: `D5/S3/Algebra/AxisAffineMaps/IdempotentCounts.count_by_kept_axes`
- Truth anchor: `D5/S3/Algebra/AxisAffineMaps/IdempotentCounts.kept_axes_and_pinned_values`
- Truth anchor: `D5/S3/Algebra/AxisAffineMaps/IdempotentCounts.total_count_iff`
