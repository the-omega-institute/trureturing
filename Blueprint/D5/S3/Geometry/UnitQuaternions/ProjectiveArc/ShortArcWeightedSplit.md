# The weighted short-arc split at fixed separation

## Abstract

At a fixed interior separation the inner and outer splits determine all minimizing lifts.

**Theorem 1.1 (The minimizing lifts for the two pins).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ProjectiveArc/ShortArcWeightedSplit.fixed_middle_short_arc_split_3432`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ProjectiveArc/ShortArcWeightedSplit.fixed_middle_short_arc_split_3432` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take orthonormal I,J, pins A = (3I + 4J)/5 and B = (-3I + 4J)/5, and tangent F = (-4I + 3J)/5. Let q(t) = cos(t)A + sin(t)F and δ = arccos(7/25). For 0 < d < δ, let x be the weighted split with weights l,r at length δ − d and let s be the split with weights a,b at length d. The four split weights are positive and the middle weight η is nonnegative. The minimum at separation d is C(a,b;d) + η sin² d + C(l,r;δ − d). It is attained exactly at the independent signs of v = q(x), u = q(x + s) and w = q(x + d), in that order along the arc.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ProjectiveArc/ShortArcWeightedSplit.fixed_middle_short_arc_split_3432`
- Dependency: [D5/S3/Geometry/UnitQuaternions/ProjectiveArc/WeightedAngleMinimum](WeightedAngleMinimum.md)
