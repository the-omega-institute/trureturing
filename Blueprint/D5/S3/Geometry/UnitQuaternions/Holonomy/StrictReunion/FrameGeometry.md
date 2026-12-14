# Tangent frames at a strict native reunion

## Abstract

The two tangent rotations at a strict native reunion.

**Theorem 1.1 (Angles, cube rotations and sharp tangent loss).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/Holonomy/StrictReunion/FrameGeometry.strict_reunion_frames`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/Holonomy/StrictReunion/FrameGeometry.strict_reunion_frames` (`✓ std3`). ∎

*Citation.* Auric & Lexa (2026). *Two tangent frames at a strict orthogonal reunion*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/719dd3eb22d671cc519ee57d769e3bee50bddaeb/books/quantum-geometry/en/ch38-s18-taiji-clifford-hopf-and-sixty-four-hexagram-fractran-gates.md>.

*Commentary.*

Take three unit native rotors with real part one half. Assume the direct and stitched gates agree at the signed endpoint and the three vertices are pairwise orthogonal. In the oriented tangent frame, round transport is a quarter-turn and the returned gate differential is a signed three-cycle.

The two rotations have angles π/2 and 2π/3. Their relative rotation has angle π. The axes have squared inner product 1/3, and the generated group consists of the 24 proper signed axis permutations. The sum of the two squared chords is at least one for every unit tangent, with a unit tangent attaining equality. In the adapted frame equality holds exactly when −x = s y and z = 2x, with s = +1 for (x,y,z) ↦ (z,−x,−y) and s = −1 for (x,y,z) ↦ (y,z,x).

Auric and Lexa’s manuscript gives the proposition, with the written tangent calculation by loning. In the Lean proof the frame comes from the relative imaginary quaternions along the two outgoing arcs. The quaternion basis carries the exact reunited gate into this frame. The chord loss reduces to two squares in its coordinates. [Written calculation](https://github.com/the-omega-institute/trureturing-books/issues/6142#issuecomment-7432761916).

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Holonomy/StrictReunion/FrameGeometry.strict_reunion_frames`
- Dependency: [D5/S3/Geometry/UnitQuaternions/Holonomy/OctantTraceFrame](../OctantTraceFrame.md)
- Dependency: [D5/S3/Geometry/UnitQuaternions/Holonomy/StrictReunion/OrthogonalTransport](OrthogonalTransport.md)
