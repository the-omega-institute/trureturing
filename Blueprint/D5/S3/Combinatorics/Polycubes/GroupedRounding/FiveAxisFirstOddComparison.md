# The first odd-radius comparison on five axes

## Abstract

The grouped floor gaps agree at radii one and five for five-axis natural-threshold covers with a single exceptional membership pattern.

**Theorem 1.1 (No discrepancy between radii one and five).**

Lean statement: `D5/S3/Combinatorics/Polycubes/GroupedRounding/FiveAxisFirstOddComparison.refutes_first_odd_comparison_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/GroupedRounding/FiveAxisFirstOddComparison.refutes_first_odd_comparison_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take a finite cover on five bilateral axes whose upward closure is given by natural weights and quota. List all rows of the cover, allowing repetitions. The designated occupied pattern differs from its initial value somewhere in the listing. Every other occupied pattern changes at most twice. There is no such cover and listing with unequal grouped floor gaps at radii one and five.

At radius one the label box is a singleton, so the real and grid optima agree. At radius five sort the axes by descending weight. If a coalition wins, any coalition with at least as many members in each prefix also wins. This property places every sorted weighted family in the finite enumeration.

For each certified family a parity-grid point supplies a lower bound. A nonnegative linear combination of the box and score inequalities cancels every axis label and bounds the real score strictly below that lower bound plus two. Nonnegative grid labels extend the lower bound from the inclusion-minimal rows to every row.

The exceptional minimal family has masks 3, 13, 21, 25 and 30 with axis zero as the least significant bit. These five rows occur in every cover for that family. Their five membership columns are distinct. In every permutation of the five rows at least two columns change more than twice. Taking a subsequence can only decrease the change count, so extra or repeated rows cannot make the family eligible.

Both floor gaps are therefore zero for this comparison. The later odd-radius comparisons and the least uniform cutoff in five dimensions require further results.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedRounding/FiveAxisFirstOddComparison.refutes_first_odd_comparison_gap`
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/FiniteOddRadiusOnset](FiniteOddRadiusOnset.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/FourAxisOddRadiusOnset](FourAxisOddRadiusOnset.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/IntervalThresholdObstruction](../IntervalThresholdObstruction.md)
