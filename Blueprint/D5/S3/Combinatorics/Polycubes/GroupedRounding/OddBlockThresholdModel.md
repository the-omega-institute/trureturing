# A weighted cover with one odd block

## Abstract

Five weighted rows with one odd block give explicit real and grid score laws.

**Theorem 1.1 (A natural-threshold cover with exact scores).**

Lean statement: `D5/S3/Combinatorics/Polycubes/GroupedRounding/OddBlockThresholdModel.weighted_cover_exists`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/GroupedRounding/OddBlockThresholdModel.weighted_cover_exists` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a nonnegative integer a, put m = 2a+1. Take five weights m times (5,4,12,12,9), and m unit weights. The quota is 29m and the total weight is 43m. The complete five-row listing generates exactly the winning sets by upward closure.

One occupied membership pattern changes exactly three times and every other pattern changes at most twice. No occupied pattern belongs to all five rows. The repeated block has one shared membership pattern.

Write the radius as 2h+1. For h at most a, the real and grid optima both equal 4h-2a. For h greater than a, the real optimum is 3h+1-a. The grid optimum is below it by two when h-a is odd and by one when h-a is even. Explicit labels attain these scores and the row inequalities give the matching bounds.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedRounding/OddBlockThresholdModel.weighted_cover_exists`
- Dependency: [D5/S3/Combinatorics/Polycubes/IntervalGroupedScore](../IntervalGroupedScore.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/IntervalThresholdObstruction](../IntervalThresholdObstruction.md)
