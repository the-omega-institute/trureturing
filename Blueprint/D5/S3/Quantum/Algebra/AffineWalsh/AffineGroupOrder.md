# Unit groups and reset division of the encoded affine action

## Abstract

The encoded affine action has a strict unit-group hierarchy and divides a product of three regular scalar reset wreaths.

**Theorem 1.1 (Division by three regular scalar reset wreaths).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/AffineGroupOrder.chapterAffine_divides_regularResetWreath`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/AffineGroupOrder.chapterAffine_divides_regularResetWreath` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The quadratic field over the two-element field has digit order zero, one, omega, and one plus omega. The digit addition and multiplication tables agree with its field operations. Each encoded coordinate update is therefore the scalar affine endomorphism determined by its two coefficients. Componentwise composition transfers the three-axis product of the scalar division to the actual encoded affine monoid.

**Theorem 1.2 (No aperiodic divisor realizes the full encoded affine monoid).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/AffineGroupOrder.chapterAffine_not_aperiodic_divisor`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/AffineGroupOrder.chapterAffine_not_aperiodic_divisor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The scalar translation by one is a nonidentity unit. Consecutive powers can never agree, by group cancellation. The same witness transfers to the encoded product. Eventual stabilization passes to submonoids and surjective homomorphic images, hence no aperiodic divisor realizes this action.

**Definition 1.3 (Unit coordinates of the encoded affine group).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/AffineGroupOrder.chapterAffineUnitCoordinates`

*Formalization.* `D5/S3/Quantum/Algebra/AffineWalsh/AffineGroupOrder.chapterAffineUnitCoordinates` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Transport units through the encoded monoid equivalence. Units in the product are coordinatewise units, which are the invertible scalar affine maps.

**Theorem 1.4 (Three proper inclusions of finite affine unit groups).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/AffineGroupOrder.strict_affine_unit_hierarchy`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/AffineGroupOrder.strict_affine_unit_hierarchy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Pure scalar actions fix zero while a nonzero translation moves it. In the binary coordinates of one axis the shear fixes zero and one but moves omega, which a scalar affine map fixing those two points cannot do. On the six-bit space a shear between axes makes one output axis depend on another input axis, which cannot occur for a product of separate axis actions.

**Theorem 1.5 (Cardinality of scalar affine units).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/AffineGroupOrder.scalarAffineOrder`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/AffineGroupOrder.scalarAffineOrder` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A scalar affine unit is determined by its nonzero multiplier and its shift. Over a finite field with q elements the two choices give (q minus one) times q units.

**Theorem 1.6 (Cardinality of binary affine units).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/AffineGroupOrder.binaryAffineOrder`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/AffineGroupOrder.binaryAffineOrder` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In n binary coordinates, an affine unit consists of an invertible linear map and an arbitrary translation. Its order is the general linear group order times two to the nth power. This formula applies to two and six coordinates.

The pinned Mathlib affine-map and matrix equivalences also count all binary affine endomorphisms. There are n squared matrix bits and n translation bits, giving 42 parameter bits in dimension six.

**Definition 1.7 (The encoded affine unit group is a product of three alternating groups).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/AffineGroupOrder.chapterAffineUnitAlternating`

*Formalization.* `D5/S3/Quantum/Algebra/AffineWalsh/AffineGroupOrder.chapterAffineUnitAlternating` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Transport the scalar-affine unit action through the original quadratic field digit equivalence. Its image is exactly the even permutations on the four digits by the one-axis affine permutation theorem. The field digit action is faithful, and the three axes compose independently.

## References

- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/AffineGroupOrder.binaryAffineOrder`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/AffineGroupOrder.chapterAffineUnitAlternating`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/AffineGroupOrder.chapterAffineUnitCoordinates`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/AffineGroupOrder.chapterAffine_divides_regularResetWreath`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/AffineGroupOrder.chapterAffine_not_aperiodic_divisor`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/AffineGroupOrder.scalarAffineOrder`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/AffineGroupOrder.strict_affine_unit_hierarchy`
- Dependency: [D5/S3/Quantum/Algebra/AffineWalsh/AxisAlternating](AxisAlternating.md)
- Dependency: [D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine](FiniteAffine.md)
- Dependency: [D5/S3/Quantum/Algebra/AffineWalsh/RationalExtension](RationalExtension.md)
- Dependency: [D5/S3/Quantum/Algebra/AffineWalsh/ResetWreathDivision](ResetWreathDivision.md)
