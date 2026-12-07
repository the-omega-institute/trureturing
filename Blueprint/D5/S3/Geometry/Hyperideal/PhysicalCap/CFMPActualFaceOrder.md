# The corrected face-order angle bound

## Abstract

The corrected face-order angle bound

**Theorem 1.1 (Each original owner upper face has a strict full turn in cofactor coordinates).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualFaceOrder.true_owner_full_turn`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualFaceOrder.true_owner_full_turn` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two diagonal cofactors of the vertex Gram matrix use the two adjacent faces through the target edge. Accordingly the four incident slots are grouped by third vertex, not by target endpoint. The original winding rows and signed corner comparisons, now in this order, supply a lower bound for twelve sectors; all other sectors add nonnegative arccos contributions. The statement concerns the fixed 160-tetrahedron shared-owner carrier. It neither assembles a hyperbolic metric nor solves general CFMP.

## References

- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualFaceOrder.true_owner_full_turn`
- Dependency: [D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalWinding](CFMPPhysicalWinding.md)
