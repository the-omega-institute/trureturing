# Fixed and adaptive readings of an octant transport

## Abstract

Terminal trace readings distinguish proper signed rotations of the three tangent axes.

**Theorem 1.1 (Signed axes and body diagonals).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/Holonomy/OctantAdaptiveReadout.physical_class_readout`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/Holonomy/OctantAdaptiveReadout.physical_class_readout` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each of the 24 proper signed axis actions induces a distinct permutation of the four unoriented body diagonals. This identification preserves composition. Trace is recovered from the cycle type, and the positive quarter turns give the prescribed three permutations. The inverse reverses each diagonal permutation.

**Theorem 1.2 (Conjugacy readout).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/Holonomy/OctantAdaptiveReadout.full_class_readout`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/Holonomy/OctantAdaptiveReadout.full_class_readout` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two diagonal permutations have the same readout exactly when a conjugating permutation exists.

**Theorem 1.3 (Fixed traces and single-axis ambiguity).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/Holonomy/OctantAdaptiveReadout.finite_readout_counts`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/Holonomy/OctantAdaptiveReadout.finite_readout_counts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The unknown rotation and the reference use the same known oriented axes. The exact reading is the trace or the conjugacy class of the product with the reference on the left. Identity, the first and second quarter turns, and their product give 24 distinct trace strings. Using identity and the six single-axis references yields 18 singleton fibers and three two-element fibers for either trace or conjugacy class. After the identity reading, the five conjugacy classes admit 1, 5, 3, 6 and 5 occupied leaves in two further readings. The class order is identity, edge-axis half turn, coordinate-axis half turn, third turn and quarter turn.

**Theorem 1.4 (Optimal decision tree recurrence).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/Holonomy/OctantAdaptiveReadout.maximum_leaves`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/Holonomy/OctantAdaptiveReadout.maximum_leaves` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For first reference R, group candidates g by the conjugacy class of the product Rg. The continuation is chosen independently for each observed class, so the maximum sums the optimal occupied leaves of the children and takes the largest sum over all references.

**Theorem 1.5 (Exactly twenty occupied leaves in three readings).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/Holonomy/OctantAdaptiveReadout.three_query_optimum`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/Holonomy/OctantAdaptiveReadout.three_query_optimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Left multiplication by the first reference relabels the unknown rotations and reindexes the later reference choices. Thus every first reference gives the same optimum. A three-reading strategy can occupy at most twenty leaves, and one attains twenty. Under a uniform prior, choosing one rotation at each occupied leaf gives success probability twenty out of twenty-four.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Holonomy/OctantAdaptiveReadout.finite_readout_counts`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Holonomy/OctantAdaptiveReadout.full_class_readout`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Holonomy/OctantAdaptiveReadout.maximum_leaves`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Holonomy/OctantAdaptiveReadout.physical_class_readout`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Holonomy/OctantAdaptiveReadout.three_query_optimum`
