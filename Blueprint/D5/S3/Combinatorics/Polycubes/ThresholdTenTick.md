# Floored ticks through radius plus ten

## Abstract

The grouped real score determines the exact odd-radius tick through ten extra axes.

The private radius_plus_ten_carrier_count counts nested carriers of equal cost at width k=r+10 for odd r≥3. Write I for the gain in the intersection of the distinct same-parity minimal winners A and C over the other pair B and D. Write P for the sum of the two private part sizes of A and C, and R for the common size of B and D plus the number of axes outside their union. Cost equality gives k=(r+1)I+P+R. Strict nesting gives I≥1, and minimality and parity give even P≥2. Either I=1, or I=2 with (r,P,R) equal to (3,2,3), (3,4,1), or (5,2,1).

The private nested_ten_excluded rules out a nested tie between opposite-parity global minima at width r+10 for distinct A and C. It uses the complete two-change order and the lower bound on every pair cost. If the larger union misses an axis, restriction gives the nine-extra-axis contradiction. If it covers all axes, R is the anchor intersection size. The one-gain exchange handles I=1. For I=2, P=2 gives one private axis per witness, and (r,P,R)=(3,4,1) gives the thirteen-axis exclusion.

The private ten_axis_exclusion rules out a global minimum in each row-size parity class for the complete two-change order at odd r≥3 and k≤r+10. At k≤r+9 it applies the earlier exclusion. At k=r+10 it uses the general lower-bound theorem with nested_ten_excluded to force k≥r+11.

**Theorem 1.1 (Equal floored ticks through radius plus ten).**

Lean statement: `D5/S3/Combinatorics/Polycubes/ThresholdTenTick.threshold_equal_floored_tick_through_ten`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/ThresholdTenTick.threshold_equal_floored_tick_through_ten` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use one complete nonempty listing of all minimal winners of a natural-weight threshold with at most two changes per axis. If r is odd and at least three and k≤r+10, the real grouped score has an attained greatest value s. At natural distance D the grouped evaluator gives the natural conversion of the floor of (2(r+1)D−kr+s)/2. A loss of two requires opposite-parity global minima. A missing axis reduces the width. The covering case splits between one gain, two gains with singleton private parts, and the thirteen-axis case with one common axis and four private axes in total. In a wall-free rectangle with k bilateral axes, use absolute margin gaps as weights and the natural conversion of floor((2D − base capacity + total weight + 1)/2) as quota. The positive aligned sign selects the larger margin and selects the right margin at a tie. Require a nonempty feasible sign family, D at least k, a complete two-change order of the minimal positive sets and an attainable tick at width r+1. The rectangle identity then gives the least attainable tick. The remaining odd range for this proof is 3≤r≤k−11.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/ThresholdTenTick.threshold_equal_floored_tick_through_ten`
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedFillTick](GroupedFillTick.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdCoveringOneGain](ThresholdCoveringOneGain.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdCoveringTwoGain](ThresholdCoveringTwoGain.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdNineTick](ThresholdNineTick.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdPairOptima](ThresholdPairOptima.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdRelaxedTick](ThresholdRelaxedTick.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdThirteenAxisRows](ThresholdThirteenAxisRows.md)
