# Distance and marked erasures for octant transport

## Abstract

The terminal trace and conjugacy-class instruments have the same sharp fixed-list distances and marked-erasure budgets.

**Theorem 1.1 (Upper bound at every fixed length).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/Holonomy/OctantDistanceAndErasures.fixed_relative_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/Holonomy/OctantDistanceAndErasures.fixed_relative_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For either readout alphabet and every list of n proper cube-rotation references, there are two distinct hidden rotations whose outcome words differ at no more than floor(5n/12) positions. Repetitions count as separate positions. Pairing each hidden rotation with its product by one fixed axial half-turn produces twelve pairs, of which each reference separates five.

**Theorem 1.2 (Exact ambiguity criteria for a fixed list).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/Holonomy/OctantDistanceAndErasures.fixed_fault_criteria`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/Holonomy/OctantDistanceAndErasures.fixed_fault_criteria` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two hidden rotations can give the same flagged-erasure report with at most one missing symbol exactly if their fixed outcome words differ in at most one position. They can both give a common legal report with at most one substituted symbol each exactly if their words differ in at most two positions.

**Theorem 1.3 (Exact fixed-list lengths for distance two and three).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/Holonomy/OctantDistanceAndErasures.fixed_budgets`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/Holonomy/OctantDistanceAndErasures.fixed_budgets` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Even with the full conjugacy class, no fixed list of at most five references separates every distinct pair twice, and no fixed list of at most nine separates every pair three times. Lists of six and ten attain the respective distances using only traces and therefore also using full classes. The lower bounds count separations inside the four-element cosets of the Klein four subgroup and use the two parity totals.

**Theorem 1.4 (Exact distance of repeated complete scans).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/Holonomy/OctantDistanceAndErasures.repeated_scan_optimum`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/Holonomy/OctantDistanceAndErasures.repeated_scan_optimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Repeating a complete twenty-four-reference scan k times gives minimum Hamming distance 10k for both alphabets. In each alphabet every distinct pair is separated at least 10k times and some pair attains 10k.

**Theorem 1.5 (Optimal adaptive marked-erasure budget).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/Holonomy/OctantDistanceAndErasures.marked_erasure_optimum`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/Holonomy/OctantDistanceAndErasures.marked_erasure_optimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With at most e marked erasures, a guaranteed adaptive strategy for either alphabet needs four plus e readings. It suffices to retry a lost reading of the four-reference trace schedule. Erasing the first e readings leaves a clean strategy whose three-reading capacity is only twenty outcomes for the twenty-four rotations.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Holonomy/OctantDistanceAndErasures.fixed_budgets`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Holonomy/OctantDistanceAndErasures.fixed_fault_criteria`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Holonomy/OctantDistanceAndErasures.fixed_relative_bound`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Holonomy/OctantDistanceAndErasures.marked_erasure_optimum`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Holonomy/OctantDistanceAndErasures.repeated_scan_optimum`
- Dependency: [D5/S3/Geometry/UnitQuaternions/Holonomy/OctantAdaptiveReadout](OctantAdaptiveReadout.md)
