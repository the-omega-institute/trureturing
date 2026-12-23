# Lifted edge walks retain the tetrahedral action and kill the squared meridians

## Abstract

Lifted edge walks retain the tetrahedral action and kill the squared meridians

**Theorem 1.1 (Connectedness of the open cover).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/DevelopingTransport.connected_faces`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/DevelopingTransport.connected_faces` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The tree reaches every face while a meridian changes sheets. Relabelling the sheets changes only chart coordinates, so each lifted face can be reached for any simple branching.

**Theorem 1.2 (Residual tetrahedral holonomy).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/DevelopingTransport.branched_cover_full_holonomy`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/DevelopingTransport.branched_cover_full_holonomy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An edge crossing keeps the shared signed axes and flips the opposite one. The five based loops reach all tetrahedral permutations. One meridian and the second based loop have the same action, but only the meridian changes sheets. Their composition corrects the sheet without changing the permutation.

**Theorem 1.3 (An orientation-reversing closed walk).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/DevelopingTransport.branched_cover_orientation_reversing_loop`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/DevelopingTransport.branched_cover_orientation_reversing_loop` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The reflected top-to-bottom seam reverses orientation. Two basis loops cross it oddly and have opposite sheet displacements, so one gives a closed orientation-reversing walk in each cover.

**Theorem 1.4 (Trivial transport at the filled vertices).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/DevelopingTransport.filled_meridian_transport`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/DevelopingTransport.filled_meridian_transport` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A small loop about a branch point projects to two turns of the original link. Each original meridian is a half-turn, so its square acts as the identity.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/DevelopingTransport.branched_cover_full_holonomy`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/DevelopingTransport.branched_cover_orientation_reversing_loop`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/DevelopingTransport.connected_faces`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/DevelopingTransport.filled_meridian_transport`
- Dependency: [D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/CellGluing](CellGluing.md)
