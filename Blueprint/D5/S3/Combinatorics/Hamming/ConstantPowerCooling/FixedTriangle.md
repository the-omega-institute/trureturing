# Fixed points in the shadow

## Abstract

Cross-orbit avoidance forces a triangle and a fourth edge on fixed points.

**Theorem 1.1 (Avoiding one point in each orbit).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FixedTriangle.fixed_triangle_extra_edge`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FixedTriangle.fixed_triangle_extra_edge` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each nine-set uses at most one moving orbit of size seven. Avoiding a point in each orbit leaves at most six moving points, so three fixed points form a triangle. A fourth active fixed point belongs to a member with at least two fixed points, giving another edge.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FixedTriangle.fixed_triangle_extra_edge`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/Shadows](Shadows.md)
