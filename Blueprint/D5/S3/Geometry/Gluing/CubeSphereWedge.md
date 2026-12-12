# Based postcomposition and quotient descent

## Abstract

Based maps and homotopies for wedges of square quotients.

**Definition 1.1 (Action on the second homotopy group).**

Lean statement: `D5/S3/Geometry/Gluing/CubeSphereWedge.postcompose`

*Formalization.* `D5/S3/Geometry/Gluing/CubeSphereWedge.postcompose` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Postcomposition preserves relative homotopies of square loops and commutes pointwise with concatenation along a coordinate. The product formula uses Mathlib's order, which places the second factor on the first half of the square.

**Definition 1.2 (Maps from the wedge).**

Lean statement: `D5/S3/Geometry/Gluing/CubeSphereWedge.descendWedge`

*Formalization.* `D5/S3/Geometry/Gluing/CubeSphereWedge.descendWedge` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Maps that send all summand basepoints to one point descend through the ordinary wedge quotient. Its distinguished class also handles the empty family.

**Definition 1.3 (Homotopies of wedge maps).**

Lean statement: `D5/S3/Geometry/Gluing/CubeSphereWedge.descendWedgeHomotopy`

*Formalization.* `D5/S3/Geometry/Gluing/CubeSphereWedge.descendWedgeHomotopy` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The relative homotopies of the restrictions give paths with a common constant value at the summand basepoints. Gluing in the compact-open path space and evaluating gives a jointly continuous homotopy fixing the wedge point.

**Definition 1.4 (Homotopies from equal square classes).**

Lean statement: `D5/S3/Geometry/Gluing/CubeSphereWedge.sphereHomotopyOfClass`

*Formalization.* `D5/S3/Geometry/Gluing/CubeSphereWedge.sphereHomotopyOfClass` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Equality in the second homotopy group supplies a homotopy relative to the square boundary. It descends to the square quotient with its boundary class fixed.

**Definition 1.5 (Realizing an integer matrix).**

Lean statement: `D5/S3/Geometry/Gluing/CubeSphereWedge.matrixMap`

*Formalization.* `D5/S3/Geometry/Gluing/CubeSphereWedge.matrixMap` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each column gives a concatenation of summand loops with integer multiplicities. Zero uses a constant, and negative multiplicity uses coordinate reflection. The resulting square maps descend and glue to a based map of wedges.

**Theorem 1.6 (The classes of a composite).**

Lean statement: `D5/S3/Geometry/Gluing/CubeSphereWedge.matrixMap_comp_class`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Gluing/CubeSphereWedge.matrixMap_comp_class` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On each input summand the resulting class is the product of target summand classes raised to the entries of the corresponding matrix product column.

**Definition 1.7 (Two inverse homotopies).**

Lean statement: `D5/S3/Geometry/Gluing/CubeSphereWedge.matrixBasedEquivalence`

*Formalization.* `D5/S3/Geometry/Gluing/CubeSphereWedge.matrixBasedEquivalence` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For inverse matrices the identity columns give the identity class on every summand in both composites. The descended homotopies fix the wedge point.

## References

- Truth anchor: `D5/S3/Geometry/Gluing/CubeSphereWedge.descendWedge`
- Truth anchor: `D5/S3/Geometry/Gluing/CubeSphereWedge.descendWedgeHomotopy`
- Truth anchor: `D5/S3/Geometry/Gluing/CubeSphereWedge.matrixBasedEquivalence`
- Truth anchor: `D5/S3/Geometry/Gluing/CubeSphereWedge.matrixMap`
- Truth anchor: `D5/S3/Geometry/Gluing/CubeSphereWedge.matrixMap_comp_class`
- Truth anchor: `D5/S3/Geometry/Gluing/CubeSphereWedge.postcompose`
- Truth anchor: `D5/S3/Geometry/Gluing/CubeSphereWedge.sphereHomotopyOfClass`
- Dependency: [D5/S3/Geometry/CompactWedgeFiniteFactor](../CompactWedgeFiniteFactor.md)
