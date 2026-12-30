# Eventual odd-radius periodicity for a fixed cover

## Abstract

Every fixed cover has an eventual period for its odd-radius floor discrepancy.

**Theorem 1.1 (The grouped floor discrepancy eventually repeats).**

Lean statement: `D5/S3/Combinatorics/Polycubes/GroupedRounding/ArbitraryCoverOddPeriod.floor_gap_eventual_odd_period`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/GroupedRounding/ArbitraryCoverOddPeriod.floor_gap_eventual_odd_period` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a finite family of rows on k axes and a complete listing of that family. There are natural numbers q greater than zero and K such that the grouped floor discrepancy at radius 2(n + q) + 1 equals the discrepancy at radius 2n + 1 for all n at least K.

A rational maximizer of the homogeneous score problem on the nonnegative unit box gives an integral direction after clearing denominators. Doubling the direction preserves parity and raises both the rounded real optimum and the grid optimum by at least the same integer amount. The homogeneous problem bounds both scores from above. In each residue class, the nonnegative integer residual can only decrease, so both score increments are eventually exact. Their common increment cancels in the gap.

**Theorem 1.2 (The physical least-tick discrepancy has the same period).**

Lean statement: `D5/S3/Combinatorics/Polycubes/GroupedRounding/ArbitraryCoverOddPeriod.physical_gap_eventual_odd_period`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/GroupedRounding/ArbitraryCoverOddPeriod.physical_gap_eventual_odd_period` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a reachable wall-free rectangle at distance at least the number of bilateral axes, take a complete listing of an exact cover. At odd radii 2n + 1 and 2(n + q) + 1, compare the floored relaxed timing estimate with the least attainable tick at the corresponding width, when both ticks exist. The exact-cover readout identifies these errors with the grouped discrepancies.

The period and starting radius may depend on the cover. This result places no limit on the number of varying membership patterns. The least period and a numerical starting radius remain separate questions.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedRounding/ArbitraryCoverOddPeriod.floor_gap_eventual_odd_period`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedRounding/ArbitraryCoverOddPeriod.physical_gap_eventual_odd_period`
- Dependency: [D5/S3/Combinatorics/Polycubes/FillTimePeriodicity](../FillTimePeriodicity.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/FiniteOddRadiusOnset](FiniteOddRadiusOnset.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/RealAxisScores](RealAxisScores.md)
