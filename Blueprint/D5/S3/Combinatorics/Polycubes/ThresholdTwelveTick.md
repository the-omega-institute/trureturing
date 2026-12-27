# Floored ticks through radius plus twelve

## Abstract

The grouped real score determines the exact odd-radius tick through twelve extra axes.

At odd r≥3 and k=r+12, an opposite-parity tie between globally minimum pairs reduces to nested carriers. Write I for the gained intersection axes of the smaller-union pair, P for its total private axes, and R for the larger-union pair’s common and omitted axes. Equal costs give k=(r+1)I+P+R with even P≥2. The remainder R is odd, and at most three intersection axes can be gained. An omitted axis lets the proof restrict to radius plus eleven.

For covering anchors, R is their common size. One gain uses the existing one-axis exchange. With two gains and more than two private axes, the four-private cases have (r,R)=(3,3) or (5,1), and the six-private case has (r,R)=(3,1). The general two-gain exchanges apply with these nonempty common parts. Three gains force r=3, a one-axis common part and singleton private parts, so the general odd-radius singleton exchange excludes the tie.

**Theorem 1.1 (Equal floored ticks through radius plus twelve).**

Lean statement: `D5/S3/Combinatorics/Polycubes/ThresholdTwelveTick.threshold_equal_floored_tick_through_twelve`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/ThresholdTwelveTick.threshold_equal_floored_tick_through_twelve` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The weights and quota are natural numbers. The listing of minimal winners is complete and nonempty, with at most two membership changes per axis. At odd r≥3 and k≤r+12, the real grouped score attains its greatest value s and the grouped evaluator gives the natural conversion of the floor of (2(r+1)D−kr+s)/2 at natural distance D. For a wall-free rectangle the absolute bilateral margin gaps are weights, with positive signs aligned to the larger margin and the right margin chosen at a tie. The quota is the nonnegative part of the ceiling of (2D − base capacity + total gap weight)/2. Every feasible positive set contains a minimal winner. With feasible signs, D≥k, the stated order and attainability at width r+1, rectangle_tick_eq identifies the grouped tick with the least attainable tick. The remaining odd range under this argument is 3≤r≤k−13.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/ThresholdTwelveTick.threshold_equal_floored_tick_through_twelve`
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedFillTick](GroupedFillTick.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdCoveringOneGain](ThresholdCoveringOneGain.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdCoveringTwoGain](ThresholdCoveringTwoGain.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdElevenTick](ThresholdElevenTick.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdOddSingletonGains](ThresholdOddSingletonGains.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdPairOptima](ThresholdPairOptima.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdRelaxedTick](ThresholdRelaxedTick.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdTwoGainPrivateRows](ThresholdTwoGainPrivateRows.md)
