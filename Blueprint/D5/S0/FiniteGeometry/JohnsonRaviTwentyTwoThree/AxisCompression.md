# Coordinate compression in the ternary cube

## Abstract

Coordinate compression in the ternary cube

**Theorem 1.1 (A joint upper bound on the three axial overlaps).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/AxisCompression.exists_axis_profile_inputs`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/AxisCompression.exists_axis_profile_inputs` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every cube subset admits three decreasing rows of heights between zero and three, with successive rows pointwise dominated by the preceding row. Their total mass is the size of the subset, and their three axis scores simultaneously bound its three overlaps. Compression preserves size and weakly increases every axial overlap. The sum of coordinate representatives strictly decreases whenever a compression changes the set.

**Theorem 1.2 (Checked axis profiles of the small ideals).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/AxisCompression.ideal_axis_profile`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/AxisCompression.ideal_axis_profile` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a decreasing triple of allowed height rows of total mass at most nine, a profile in the table for that mass pointwise dominates the sorted axis scores. The checker enumerates the allowed height rows and tests the domination inequality.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/AxisCompression.exists_axis_profile_inputs`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/AxisCompression.ideal_axis_profile`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviTwentyOneShiftMaximum](../JohnsonRaviTwentyOneShiftMaximum.md)
