# Strict full-turn lower bounds in true face order

## Abstract

Exact rational winding of literal physical face-row words

**Theorem 1.1 (Verify the real face-row direction table at exact corners).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalWinding.physical_winding_corner_checks`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalWinding.physical_winding_corner_checks` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two transverse rows refer to the actual faces containing the target edge. All 26 exact signed corner tables use rational directions rather than decimal angles.

**Theorem 1.2 (Apply the winding certificate to every original owner row).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalWinding.literal_physical_prefix_angles`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalWinding.literal_physical_prefix_angles` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The original connected carrier's own occurrence rows are converted to face order. Each certified finite prefix strictly exceeds a full turn. The geometric full-box lifting and co-volume gluing are separate from this declaration.

**Theorem 1.3 (Turn the rational corner tests into actual sector-angle bounds).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalWinding.physical_sector_angle_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalWinding.physical_sector_angle_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each certified face-row word and each choice of side lengths within its physical box, the exact integer tests imply the rational direction angle is a lower bound on the actual normalized face-row angle. The conversion preserves signs and the powers of twenty, then consumes the real corner-box theorem. The shared co-volume minimization and topological gluing remain written.

**Theorem 1.4 (A certified physical prefix makes the full owner angle exceed a full turn).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalWinding.physical_owner_full_turn`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalWinding.physical_owner_full_turn` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take any occurrence row of the original 160-tetrahedron pairing. Under the physical upper-cap equality and side-box hypotheses, use one raw length per actual owner key. The finite lookup certificate gives the real corner bounds on this very prefix, and this actual prefix angle sum is strictly greater than twice pi. The omitted suffix consists only of nonnegative angles, so the full owner sum also strictly exceeds twice pi. No co-volume minimum or metric-face gluing is asserted by the Lean declaration.

## References

- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalWinding.literal_physical_prefix_angles`
- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalWinding.physical_owner_full_turn`
- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalWinding.physical_sector_angle_lower`
- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalWinding.physical_winding_corner_checks`
- Dependency: [D5/S3/Geometry/Hyperideal/CFMPRationalAngleWinding](../CFMPRationalAngleWinding.md)
- Dependency: [D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalCorner](CFMPPhysicalCorner.md)
