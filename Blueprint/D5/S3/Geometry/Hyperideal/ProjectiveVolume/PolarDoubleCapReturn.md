# Actual perpendicular polar cap reflections and their pure longitudinal return

## Abstract

Actual perpendicular polar cap reflections and their pure longitudinal return.

**Theorem 1.1 (Either oriented unit normal to the perpendicular cap gives the same reflection).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/PolarDoubleCapReturn.perpendicular_cap_unique`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/PolarDoubleCapReturn.perpendicular_cap_unique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In the existing split null coordinate model, a unit spacelike normal with zero screen coordinates and orthogonal to the marked axis point at nonzero a gives the explicit cap reflection (a²v,u/a²,y,z).

**Theorem 1.2 (The two actual cap reflections compose to a pure null boost).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/PolarDoubleCapReturn.two_geometric_caps_force_longitude`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/PolarDoubleCapReturn.two_geometric_caps_force_longitude` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For nonzero endpoint parameters a,b and supplied perpendicular unit cap normals, the ordered actual reflections scale the two null coordinates by (b/a)² and its reciprocal and fix both screen coordinates.

**Theorem 1.3 (The actual ordered seam changes rapidity by twice the signed axial endpoint separation).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/PolarDoubleCapReturn.double_cap_rapidity`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/PolarDoubleCapReturn.double_cap_rapidity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive endpoint parameters the cap pair is an ordered null-ray seam in the existing Lorentz carrier. At every point with positive null coordinates its axial logarithmic coordinate changes by 2 log(b/a). The screen coordinates are fixed.

**Theorem 1.4 (The actual double cap word commutes with any screen-only map).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/PolarDoubleCapReturn.actual_cap_pair_commutes`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/PolarDoubleCapReturn.actual_cap_pair_commutes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The pure longitudinal double-cap map commutes with every supplied screen map whose output depends only on the two original screen coordinates and leaves both null coordinates fixed.

**Theorem 1.5 (The actual cap pair fixes the Cayley block normalization).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/PolarDoubleCapReturn.actual_cayley_cap_pair`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/PolarDoubleCapReturn.actual_cayley_cap_pair` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With positive endpoints, nonzero conversion x, and the same two actual cap normals, the Cayley block on T,q reproduces the double-cap map on the null coordinates T+xq and T−xq. The parameter satisfies xL=tanh(log(b/a)).

**Theorem 1.6 (The homogeneous same-offset corridor remains timelike).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/PolarDoubleCapReturn.fixed_screen_corridor_timelike`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/PolarDoubleCapReturn.fixed_screen_corridor_timelike` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The linear crossing between two positive axis endpoints at a fixed screen vector of squared norm less than one has negative Lorentz square for every interpolation parameter in [0,1].

**Theorem 1.7 (Normalized future unit corridor preserves every certified signed cut).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/PolarDoubleCapReturn.normalized_corridor`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/PolarDoubleCapReturn.normalized_corridor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With the positive endpoint and screen-radius conditions of the homogeneous corridor, divide its coordinates by the positive square root of the negative Lorentz square. This gives a future unit point and preserves all strict signed cut inequalities supplied at both homogeneous endpoints. Attaching the normal and endpoint data to the full carrier remains a separate task.

## References

- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/PolarDoubleCapReturn.actual_cap_pair_commutes`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/PolarDoubleCapReturn.actual_cayley_cap_pair`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/PolarDoubleCapReturn.double_cap_rapidity`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/PolarDoubleCapReturn.fixed_screen_corridor_timelike`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/PolarDoubleCapReturn.normalized_corridor`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/PolarDoubleCapReturn.perpendicular_cap_unique`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/PolarDoubleCapReturn.two_geometric_caps_force_longitude`
- Dependency: [D5/S3/Geometry/Hyperideal/ProjectiveVolume/IdealAxialHolonomy](IdealAxialHolonomy.md)
