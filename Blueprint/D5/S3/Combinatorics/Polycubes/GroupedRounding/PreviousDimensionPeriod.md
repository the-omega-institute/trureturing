# A common radius step from the preceding dimension

## Abstract

The common radius step uses one fewer free coordinate.

**Theorem 1.1 (The preceding dimension bound at the explicit onset).**

Lean statement: `D5/S3/Combinatorics/Polycubes/GroupedRounding/PreviousDimensionPeriod.physical_period_at_explicit_onset`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/GroupedRounding/PreviousDimensionPeriod.physical_period_at_explicit_onset` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let k be a positive number of bilateral axes. For a reachable wall-free rectangle at distance at least k, take a complete listing of an exact cover. At odd radius 2n + 1, compare the least-tick errors at that radius and after the radius step twice the half-period bound for k minus one axes. If n is at least the existing product of the half-period and small bounds for k axes and both least ticks exist, the two errors agree.

OddPeriodScoreWitness supplies an integral direction by choosing a unit-box optimum with at least one endpoint label. ScoreGapPeriodicity uses this direction to give both optimal scores the same eventual increment after taking the real floor. Thus the floor gap is eventually periodic. Advance both radii by multiples of the established common period until the shorter step preserves the floor gap, then carry the floor-gap equality back.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedRounding/PreviousDimensionPeriod.physical_period_at_explicit_onset`
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/UniformOddRadiusPeriod](UniformOddRadiusPeriod.md)
