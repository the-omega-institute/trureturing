# The least seven-axis cutoff

## Abstract

Six is the least natural uniform cutoff for seven bilateral axes with one exceptional membership pattern.

**Theorem 1.1 (The uniform comparison from radius seven onward).**

Lean statement: `D5/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisCutoffSix.seven_axis_cutoff_six`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisCutoffSix.seven_axis_cutoff_six` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume nonempty feasible vectors, a target distance of at least seven, an exact cover indexed by the seven bilateral axes, and a row listing that meets every cover row. The exceptional membership pattern varies along the listing, and every other occupied pattern changes at most twice. At each odd radius from seven onward, the physical floor gap agrees with the gap four radii later at the respective least attainable ticks, when both ticks exist.

After sorting the threshold weights, prefix-count dominance makes the winning family upward closed. Each minimal winning mask wins, and removing any one of its present bits makes it lose. Projecting the row list onto distinct ordinary patterns gives a lower bound on the required changes. Visiting all projected rows requires at least one change per new row, and crossing between components of one-bit adjacency adds a change.

The pair prices in each residue layer have slopes given by common present ordinary axes. A positive increase in the slope requires at least one common present ordinary axis. There are at most six ordinary axes, so at most five can be absent from both rows. The sum of the two row-residue corrections is at most two. Consequently the lexicographically least slope and intercept minimize the price for every radius at least seven.

The odd number of axes shifts the two-layer integer optimum to one plus twice the best clipped value. The real optimum depends on four bounds. A direct check compares radii seven and eleven. The two endpoint comparisons cover the progressions from nine to 273 and from eleven to 275. Affine interpolation gives a constant floor gap on each progression, and the finite-window theorem yields the physical comparison.

The required-axis extension of the six-axis example changes the floor gap from one at radius five to zero at radius nine. This excludes every natural cutoff at most five and makes six least.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisCutoffSix.seven_axis_cutoff_six`
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisCutoffFiveRefutation](SevenAxisCutoffFiveRefutation.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisAbsolutePairOptima](SixAxisAbsolutePairOptima.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisEndpointArithmetic](SixAxisEndpointArithmetic.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/SortedCoverCutoff](SortedCoverCutoff.md)
