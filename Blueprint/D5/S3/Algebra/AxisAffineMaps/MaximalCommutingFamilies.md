# Points and maximal families of commuting idempotent maps

## Abstract

Over a ring with finitely many idempotents, sending a point to the idempotent axiswise affine maps that fix it is a bijection onto the located maximal commuting families exactly when these idempotents are central.

An axiswise affine map has a multiplier a(i) and a shift b(i) on every axis i and sends the point x to a(i) x(i) + b(i) on this axis. The scalars are the elements of a ring K that need not be commutative. Equality of scalars is a relation that comes with the operations of the ring, and maps and points are equal when they are equal on every axis. A map is idempotent when it equals its composite with itself.

The family fixing(c) consists of the idempotent maps that send the point c to itself. A family of idempotent maps that commute with each other is maximal when it contains every such family that contains it. It is located when, for every axis and every idempotent scalar, some map in the family has this scalar as its multiplier on this axis, or none has. With excluded middle every family is located.

The statement centralIdempotents(K) says that every scalar e with e e = e satisfies e x = x e for all scalars x. There is at least one axis.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (Points correspond to the located maximal families exactly when idempotent scalars are central).**

$$\left(\operatorname{finitelyManyIdempotents}\left(K\right) \land axiswiseChoice\right) \Rightarrow \left(\left(\left({(\forall c, \operatorname{maximal}\left(\operatorname{fixing}\left(c\right)\right) \land \operatorname{located}\left(\operatorname{fixing}\left(c\right)\right))} \land {(\forall c, d, \operatorname{fixing}\left(c\right) = \operatorname{fixing}\left(d\right) \Leftrightarrow c = d)}\right) \land {(\forall C, \left(\operatorname{maximal}\left(C\right) \land \operatorname{located}\left(C\right)\right) \Rightarrow {(\exists c, C = \operatorname{fixing}\left(c\right))})}\right) \Leftrightarrow \operatorname{centralIdempotents}\left(K\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/AxisAffineMaps/MaximalCommutingFamilies.located_maximal_families_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The hypothesis axiswiseChoice says that a point can be chosen from nonempty conditions on its single coordinates. It holds for finitely many axes, and with the axiom of choice for every type of axes. The ring may be infinite as long as it has finitely many idempotents.

Without the word located the statement for the ring with two elements would give, for every proposition p, that not p or not not p holds; the library proves this in Omega.AxisAffine.weak_excluded_middle_of_points.

This is Omega.AxisAffine.maximal_commuting_bijOn_iff_of_located.

**Theorem 1.2 (The case of a finite ring and finitely many axes).**

$$\left(\operatorname{finite}\left(K\right) \land finitelyManyAxes\right) \Rightarrow \left(\left(\left({(\forall c, \operatorname{maximalBoolean}\left(\operatorname{fixing}\left(c\right)\right))} \land {(\forall c, d, \operatorname{fixing}\left(c\right) = \operatorname{fixing}\left(d\right) \Leftrightarrow c = d)}\right) \land {(\forall C, \operatorname{maximalBoolean}\left(C\right) \Rightarrow {(\exists c, C = \operatorname{fixing}\left(c\right))})}\right) \Leftrightarrow \operatorname{centralIdempotents}\left(K\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/AxisAffineMaps/MaximalCommutingFamilies.boolean_maximal_families_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The ring and the type of axes are finite with Boolean equality tests, and families are given by Boolean membership functions. The statement maximalBoolean(C) says that the family has such a function and is maximal among the families that have one.

This is Omega.AxisAffine.maximal_commuting_bijOn_iff.

## References

- Truth anchor: `D5/S3/Algebra/AxisAffineMaps/MaximalCommutingFamilies.boolean_maximal_families_iff`
- Truth anchor: `D5/S3/Algebra/AxisAffineMaps/MaximalCommutingFamilies.located_maximal_families_iff`
