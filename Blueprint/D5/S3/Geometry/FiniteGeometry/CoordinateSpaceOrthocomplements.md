# Orthocomplements of finite coordinate spaces

## Abstract

Over a finite division ring the subspaces of the coordinate space with d coordinates have an orthocomplement exactly for d at most one, and for d equal to two with an odd number of scalars.

The letter K stands for a finite division ring, with a Boolean equality test and size(K) elements: 1 differs from 0, and every nonzero element has a left inverse. Multiplication need not be commutative. The letters U and W stand for subspaces of the space of vectors with d coordinates in K, where scalars multiply from the left. Subspaces are given by Boolean membership functions.

A map perp on the subspaces is reversing when U ⊆ W implies perp(W) ⊆ perp(U). It is an orthocomplement when it is reversing, satisfies perp(perp(U)) = U, and sends every U to a complement: the intersection of U and perp(U) is zero and their sum is the whole space.

Boolean membership is needed. The library proves in Omega.FiniteGeometry.or_not_of_complement that complements of arbitrary subspaces decide every proposition.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (An order-reversing bijection sends some line to a subspace that contains it).**

$$3 \le d \Rightarrow {(\forall perp, \left(\operatorname{reversing}\left(perp\right) \land \operatorname{reversingInverse}\left(perp\right)\right) \Rightarrow {(\exists U, \operatorname{line}\left(U\right) \land {U \subseteq \operatorname{perp}\left(U\right)})})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/CoordinateSpaceOrthocomplements.self_orthogonal_line` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The statement line(U) says that U consists of the multiples of one nonzero vector, and reversingInverse(perp) that perp has an inverse that is reversing. The map perp need not be its own inverse, and it need not send subspaces to complements.

This is Omega.FiniteGeometry.exists_self_orthogonal.

**Theorem 1.2 (The coordinate spaces with an orthocomplement).**

$${(\exists perp, \operatorname{orthocomplement}\left(perp\right))} \Leftrightarrow \left(d \le 1 \lor \left(d = 2 \land {(\exists k, \operatorname{size}\left(K\right) = 2 \cdot k + 1)}\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/CoordinateSpaceOrthocomplements.orthocomplement_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For d ≥ 3 a line inside its own image rules out a complement. For d = 2 the lines have to be exchanged in pairs, and there is one line more than there are scalars.

The theorem speaks about spaces of vectors with finitely many coordinates. It does not cover spaces of infinite dimension.

This is Omega.FiniteGeometry.exists_orthocomplement_iff.

## References

- Truth anchor: `D5/S3/Geometry/FiniteGeometry/CoordinateSpaceOrthocomplements.orthocomplement_iff`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/CoordinateSpaceOrthocomplements.self_orthogonal_line`
