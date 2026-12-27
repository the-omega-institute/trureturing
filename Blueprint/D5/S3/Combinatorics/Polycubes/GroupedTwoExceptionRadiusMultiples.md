# Parity of the gap along radius multiples

## Abstract

A sharp even-radius gap persists at odd multiples of the radius.

At even radius the offsets vanish and the group capacities scale linearly with the radius. The real maximin therefore scales by the same multiplier. If the base gap is two, rounding both exceptional counts and optimizing the remaining interval slice would beat the exact base grid optimum whenever either rounding error were less than one half. Consequently every base optimizer has half-odd-integer counts at the two exceptional patterns.

The half-grid certificate gives an optimal vector that becomes integral at any even multiple. At an odd multiple, dividing an integral optimal vector by the multiplier would give a base optimizer with exceptional counts of odd denominator, which cannot be half-odd integers. The real optimum and each grid row score are even integers at this scale. A grid witness with gap two comes from the base grid optimizer plus the integral even-multiple part of the half-grid certificate.

**Theorem 1.1 (The score gap at even and odd multiples of a base radius).**

Lean statement: `D5/S3/Combinatorics/Polycubes/GroupedTwoExceptionRadiusMultiples.grouped_gap_at_radius_multiples`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/GroupedTwoExceptionRadiusMultiples.grouped_gap_at_radius_multiples` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a complete nonempty cover order with two distinct designated occupied membership patterns and at most two changes for every other pattern. If at radius 2h the exact grid optimum is p and the real optimum is p plus two, then at radius 2nh, for each positive multiplier n, the real optimum is n(p+2). The grid optimum equals it when n is even and is two points lower when n is odd.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedTwoExceptionRadiusMultiples.grouped_gap_at_radius_multiples`
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedFillTick](GroupedFillTick.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedTwoExceptionGap](GroupedTwoExceptionGap.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedTwoExceptionHalfGrid](GroupedTwoExceptionHalfGrid.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/IntervalGroupedScore](IntervalGroupedScore.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/IntervalRowFiber](IntervalRowFiber.md)
