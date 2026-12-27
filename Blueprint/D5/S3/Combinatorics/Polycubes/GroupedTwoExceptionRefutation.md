# A sharp boundary on the number of exceptional groups

## Abstract

Two exceptional membership patterns can separate the real-score floor from the exact grouped tick.

Use eight axes numbered zero through seven and the eight rows 0145, 0146, 0346, 03567, 123567, 12347, 0247 and 0245 in that order, with digits representing axes. The eight occupied membership patterns are distinct. Their change counts are (2,3,1,2,2,4,2,2). At radius two the real box has an optimum of two: the coordinates (2,1,1,1,2,1,1,1) attain two on every row, and summing the eight inequalities bounds eight times the common score by four times the sum of the two central coordinates. The 256 grid vectors in the original box all have minimum score at most zero. The zero vector has score zero. At natural distance eight the grouped tick is sixteen and the real-score floor is seventeen.

**Theorem 1.1 (Two exceptional groups do not suffice for the even-radius floor).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/GroupedTwoExceptionRefutation.refutes_two_exception_floor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The claim quantifies over natural radius and distance, arbitrary finite covers with a complete nonempty row order, even radius and at most two occupied groups changing more than twice. It asserts that the attained real maximum gives the exact floored grouped tick. The eight-row cover refutes that claim.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedTwoExceptionRefutation.refutes_two_exception_floor`
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedFillTick](GroupedFillTick.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/IntervalGroupedScore](IntervalGroupedScore.md)
