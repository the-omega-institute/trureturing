# The literal eight-octant cell gluing has four vertex links and four branched double lifts

## Abstract

The literal eight-octant cell gluing has four vertex links and four branched double lifts

**Theorem 1.1 (The four vertex links).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/CellGluing.link_is_hexagon`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/CellGluing.link_is_hexagon` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Pair the diagonal, bottom and right sides of every lower face with their upper-face neighbours. Each quotient vertex has a six-edge link. Every face corner and every side of a link is accounted for.

**Theorem 1.2 (One turn around a lifted vertex).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/CellGluing.walk_after_link`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/CellGluing.walk_after_link` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

From either sheet at corner zero, the six successive edge crossings return to corner zero. The sheet changes precisely when an odd number of those six crossings exchange the sheets.

**Theorem 1.3 (The four double branchings).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/CellGluing.branch_gluing_unique`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/CellGluing.branch_gluing_unique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix the sheet names along the four diagonals and three successive horizontal edges of a spanning tree. A branch interchanges the sheets after each meridian. The four parity equations force all remaining edge transitions from two independent bits.

**Theorem 1.4 (The Euler characteristic of the filled gluing).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/CellGluing.simply_branched_euler`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/CellGluing.simply_branched_euler` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At each vertex the two turns of its six-edge link give one twelve-edge cycle. Exactly one lifted vertex lies above each base vertex, while each open edge and face has two lifts. The alternating cell count is four minus twenty-four plus sixteen.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/CellGluing.branch_gluing_unique`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/CellGluing.link_is_hexagon`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/CellGluing.simply_branched_euler`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/CellGluing.walk_after_link`
