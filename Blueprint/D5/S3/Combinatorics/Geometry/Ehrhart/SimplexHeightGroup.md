# The torus kernel of an integral matrix

## Abstract

The torus kernel of an integral matrix

**Definition 1.1 (Circle).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.Circle`

*Formalization.* `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.Circle` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The additive quotient of the reals by the integers.

**Definition 1.2 (rep).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.rep`

*Formalization.* `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.rep` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Use the unique representative in the half-open unit interval.

**Theorem 1.3 (rep_mem).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.rep_mem`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.rep_mem` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every representative lies in the half-open unit interval.

**Theorem 1.4 (circle_rep).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.circle_rep`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.circle_rep` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Passing to the quotient recovers the original circle element.

**Theorem 1.5 (rep_unique).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.rep_unique`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.rep_unique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A real number already in the half-open unit interval is the representative of its class.

**Theorem 1.6 (rep_cast).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.rep_cast`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.rep_cast` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The representative of the class of a real number is its fractional part.

**Definition 1.7 (castVector).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.castVector`

*Formalization.* `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.castVector` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Cast each integer coordinate into the reals.

**Definition 1.8 (torusMap).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.torusMap`

*Formalization.* `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.torusMap` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The integral square matrix acts on circle coordinates by integral linear combinations.

**Definition 1.9 (Group).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.Group`

*Formalization.* `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.Group` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The additive subgroup of torus vectors mapped to zero by the matrix.

**Definition 1.10 (coordinates).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.coordinates`

*Formalization.* `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.coordinates` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The individual coordinate projections of the kernel are additive homomorphisms.

**Definition 1.11 (modOne).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.modOne`

*Formalization.* `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.modOne` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Reduce every real coordinate modulo one.

**Theorem 1.12 (modOne_zero_iff).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.modOne_zero_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.modOne_zero_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A real vector vanishes modulo one exactly when it is an integral vector.

**Definition 1.13 (realMatrix).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.realMatrix`

*Formalization.* `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.realMatrix` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Cast each matrix entry into the reals.

**Theorem 1.14 (realMatrix_mulVec_cast).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.realMatrix_mulVec_cast`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.realMatrix_mulVec_cast` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Real matrix multiplication agrees with integral matrix multiplication on integral vectors.

**Theorem 1.15 (torusMap_modOne).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.torusMap_modOne`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.torusMap_modOne` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Integral matrix action commutes with coordinatewise reduction modulo one.

**Definition 1.16 (representative).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.representative`

*Formalization.* `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.representative` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Take the half-open representative of every coordinate of a kernel element.

**Theorem 1.17 (modOne_representative).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.modOne_representative`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.modOne_representative` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Reducing the representative vector modulo one recovers the underlying torus vector.

**Definition 1.18 (realEquiv).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.realEquiv`

*Formalization.* `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.realEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A nonzero determinant gives a real linear equivalence by matrix multiplication.

**Theorem 1.19 (realEquiv_apply).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.realEquiv_apply`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.realEquiv_apply` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The linear equivalence acts by multiplying by the real matrix.

**Definition 1.20 (Parallelepiped).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.Parallelepiped`

*Formalization.* `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.Parallelepiped` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The integral images of vectors with all coefficients in the half-open unit interval.

**Theorem 1.21 (representative_integral).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.representative_integral`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.representative_integral` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The real matrix sends the representative of each kernel element to an integral vector.

**Definition 1.22 (parallelepipedEquiv).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.parallelepipedEquiv`

*Formalization.* `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.parallelepipedEquiv` (`✓ std3`).

*Citation.* Victor Batyrev and Johannes Hofscheier (2013). *Lattice polytopes, finite abelian subgroups in SL(n,C) and coding theory*. URL: <https://arxiv.org/abs/1309.5312v1>.

*Commentary.*

For a nonzero determinant, the representative map gives a bijection between the torus kernel and the integral points of the half-open fundamental parallelepiped. This is the map in Remark 2.2.

**Theorem 1.23 (card_group).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.card_group`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.card_group` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The kernel cardinality for a nonzero determinant is its absolute value. An integral lattice quotient by the matrix image computes the same cardinality.

**Theorem 1.24 (finite_group).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.finite_group`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.finite_group` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The torus kernel is finite for a nonzero determinant.

## References

- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.Circle`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.Group`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.Parallelepiped`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.card_group`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.castVector`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.circle_rep`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.coordinates`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.finite_group`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.modOne`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.modOne_representative`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.modOne_zero_iff`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.parallelepipedEquiv`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.realEquiv`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.realEquiv_apply`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.realMatrix`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.realMatrix_mulVec_cast`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.rep`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.rep_cast`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.rep_mem`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.rep_unique`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.representative`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.representative_integral`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.torusMap`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.torusMap_modOne`
