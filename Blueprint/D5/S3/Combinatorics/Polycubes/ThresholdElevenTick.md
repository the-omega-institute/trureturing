# Floored ticks through radius plus eleven

## Abstract

The grouped real score determines the exact odd-radius tick through eleven extra axes.

At odd r≥3 and k=r+11, consider nested carriers of equal cost, with distinct same-parity minimal winners in the smaller-union pair. Write I for their strict intersection gain, P for their total private-axis count, and R for the other pair’s intersection size plus its omitted-axis count. Then k=(r+1)I+P+R with even P≥2, leaving at most three gains. An omitted axis reduces to the ten-extra-axis theorem. In the covering cases, one gain uses the earlier exchange, two gains use the private-axis bounds, and three gains occur only at r=3 with one private axis per witness.

**Theorem 1.1 (Equal floored ticks through radius plus eleven).**

Lean statement: `D5/S3/Combinatorics/Polycubes/ThresholdElevenTick.threshold_equal_floored_tick_through_eleven`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/ThresholdElevenTick.threshold_equal_floored_tick_through_eleven` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take natural weights and quota and a complete nonempty listing of all minimal winners with at most two changes per axis. If r is odd and at least three and k≤r+11, the real grouped score attains its greatest value s and the grouped evaluator gives the natural conversion of the floor of (2(r+1)D−kr+s)/2 at natural distance D. For a wall-free rectangle, number the k bilateral axes and use their absolute margin gaps as weights. Align the positive sign with the larger margin and choose the right margin at a tie. The quota is the maximum of zero and the ceiling of (2D − base capacity + total gap weight)/2. Feasible positive sets are the winners of this threshold and every such set includes a minimal winner, giving the inclusion cover used by rectangle_tick_eq. Nonempty feasible signs, D≥k, a supplied complete two-change order of the minimal positive sets and attainability at width r+1 identify the floor with the least attainable tick. The remaining odd range under this argument is 3≤r≤k−12.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/ThresholdElevenTick.threshold_equal_floored_tick_through_eleven`
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedFillTick](GroupedFillTick.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdCoveringOneGain](ThresholdCoveringOneGain.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdCoveringTwoGain](ThresholdCoveringTwoGain.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdOddSingletonGains](ThresholdOddSingletonGains.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdPairOptima](ThresholdPairOptima.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdRelaxedTick](ThresholdRelaxedTick.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdTenTick](ThresholdTenTick.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdTwoGainPrivateRows](ThresholdTwoGainPrivateRows.md)
