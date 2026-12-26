# Complementary anchors in a two-change threshold listing

## Abstract

A complementary pair obstructs a same-parity optimum formed by small intersecting rows.

**Theorem 1.1 (No small optimal pair of the opposite parity).**

Lean statement: `D5/S3/Combinatorics/Polycubes/ThresholdComplementRows.complementary_boundary_obstruction`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/ThresholdComplementRows.complementary_boundary_obstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take a complete nonempty listing of the minimal winners of a natural-weight threshold. Each axis changes membership at most twice. At radius at least one and axis count at least radius plus five, suppose every minimal-winner pair costs at least the axis count. Two complementary minimal winners rule out two further minimal winners that each have at least two axes, share exactly one axis, have total size six, and have the same row-size parity opposite to the complementary winners.

Orient each column by its disagreement with the first complementary row. Among any three further distinct rows, two of their oriented supports are comparable by inclusion. Indeed, restriction to the five positions preserves the change bound. For each of the finite orders of the five rows, the Boolean columns admitted by the bound with the two oriented anchor bits fixed force a common directed inclusion.

For a pair of rows of sizes two and four, the two-axis minimal winner meets both anchors. Its oriented support is incomparable with that of every other distinct minimal winner except the two anchors. The weight comparison forces either a proper winning subset of the four-axis row or a third minimal winner whose oriented support is incomparable with those of both given rows. For two triples, any winning set of size at most two contains a minimal winner. Pair that subset with one of the given minimal triples. Their intersection has size at most one by minimality, so their cost is at most radius plus four, below the axis count. Thus every winning triple is minimal. A heaviest-axis exchange, a crossed trade, or replacement in a complementary row supplies a third incomparable winner. The cases correspond to the placement of the four private axes.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/ThresholdComplementRows.complementary_boundary_obstruction`
- Dependency: [D5/S3/Combinatorics/Polycubes/IntervalRowFiber](IntervalRowFiber.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/IntervalThresholdObstruction](IntervalThresholdObstruction.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdPairCarriers](ThresholdPairCarriers.md)
