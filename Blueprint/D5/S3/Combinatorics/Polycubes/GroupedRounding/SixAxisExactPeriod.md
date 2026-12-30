# The least common six-axis radius period

## Abstract

The positive common eventual odd-radius steps on six bilateral axes are exactly the multiples of 120.

**Theorem 1.1 (Exact divisibility of common six-axis periods).**

Lean statement: `D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisExactPeriod.physicalCommonPeriod_six_iff_dvd`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisExactPeriod.physicalCommonPeriod_six_iff_dvd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every natural p, the physical errors at odd radii 2n + 1 and 2(n + p) + 1 agree from some common index onward exactly when 60 divides p. The family comprises reachable wall-free rectangles with six indexed bilateral axes, distance at least six and a surjective listing of an exact cover. At each width the error is the rounded-down relaxed time minus the least attainable tick.

An optimal vertex of the homogeneous unit box has at least one label at an endpoint. Otherwise the vector of labels and the score would satisfy the homogeneous equations for the active rows and hence would vanish. The remaining at most five free labels give a denominator bound of six, so the least common multiple 60 produces an integral optimal direction. The floor of the real optimum and the grid optimum eventually share the increment from that direction. The converse uses three reachable threshold covers. Their errors require factors 6, 8 and 10 in the radius shift. Together these factors require 120.

**Theorem 1.2 (Step 120 from the explicit common starting index).**

Lean statement: `D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisExactPeriod.six_axis_period_at_explicit_onset`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisExactPeriod.six_axis_period_at_explicit_onset` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a reachable wall-free rectangle with six indexed bilateral axes, distance at least six and a complete listing of an exact cover, take n at least QB with Q and B evaluated at six axes. The least ticks exist at widths 2n + 2 and 2(n + 60) + 2, and the corresponding physical errors agree.

The common step 2Q allows both radii to advance together until the eventual equality for step 120 applies. Each advance preserves the error, so the equality holds at the original radii.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisExactPeriod.physicalCommonPeriod_six_iff_dvd`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisExactPeriod.six_axis_period_at_explicit_onset`
- Dependency: [D5/S3/Combinatorics/Polycubes/ConvexFillRate](../ConvexFillRate.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/ArbitraryCoverOddPeriod](ArbitraryCoverOddPeriod.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/FiniteOddRadiusOnset](FiniteOddRadiusOnset.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/OddRadiusTwoExceptionPeriod](OddRadiusTwoExceptionPeriod.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/UniformOddRadiusPeriod](UniformOddRadiusPeriod.md)
