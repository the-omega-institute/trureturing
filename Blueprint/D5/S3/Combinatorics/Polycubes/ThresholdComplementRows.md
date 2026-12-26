# Complementary anchors in a two-change threshold listing

## Abstract

A complementary pair obstructs a same-parity optimum formed by small intersecting rows.

**Definition 1.1 (Order rows by disagreement with an anchor).**

Lean statement: `D5/S3/Combinatorics/Polycubes/ThresholdComplementRows.towardComplement`

*Formalization.* `D5/S3/Combinatorics/Polycubes/ThresholdComplementRows.towardComplement` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Inside the anchor compare by reverse inclusion. Outside the anchor compare by inclusion. Together these compare the sets of axes on which the rows disagree with the anchor.

**Theorem 1.2 (Covering anchors force a comparison).**

Lean statement: `D5/S3/Combinatorics/Polycubes/ThresholdComplementRows.covering_anchors_avoid_three_incomparable`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/ThresholdComplementRows.covering_anchors_avoid_three_incomparable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let two distinct minimal winning rows cover all axes. In a complete two-change listing, three minimal winners all containing their common axes cannot be pairwise incomparable in the disagreement order. On common axes the anchors and all three other rows agree. On the remaining axes the anchors disagree, and the order of the five selected rows forces a directed comparison common to those axes.

**Theorem 1.3 (Winning subset of a minimal winner).**

Lean statement: `D5/S3/Combinatorics/Polycubes/ThresholdComplementRows.minimal_same_of_subset`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/ThresholdComplementRows.minimal_same_of_subset` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every winning subset of a minimal winner is the entire row.

**Theorem 1.4 (No small optimal pair of the opposite parity).**

Lean statement: `D5/S3/Combinatorics/Polycubes/ThresholdComplementRows.complementary_boundary_obstruction`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/ThresholdComplementRows.complementary_boundary_obstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take a complete nonempty listing of the minimal winners of a natural-weight threshold. Each axis changes membership at most twice. At radius at least one and axis count at least radius plus five, suppose every minimal-winner pair costs at least the axis count. Two complementary minimal winners rule out two further minimal winners that each have at least two axes, share exactly one axis, have total size six, and have the same row-size parity opposite to the complementary winners.

Orient each column by its disagreement with the first complementary row. Among any three further distinct rows, two of their oriented supports are comparable by inclusion. Indeed, restriction to the five positions preserves the change bound. For each of the finite orders of the five rows, the Boolean columns admitted by the bound with the two oriented anchor bits fixed force a common directed inclusion.

For a pair of rows of sizes two and four, the two-axis minimal winner meets both anchors. Its oriented support is incomparable with that of every other distinct minimal winner except the two anchors. The weight comparison forces either a proper winning subset of the four-axis row or a third minimal winner whose oriented support is incomparable with those of both given rows. For two triples, any winning set of size at most two contains a minimal winner. Pair that subset with one of the given minimal triples. Their intersection has size at most one by minimality, so their cost is at most radius plus four, below the axis count. Thus every winning triple is minimal. A heaviest-axis exchange, a crossed trade, or replacement in a complementary row supplies a third incomparable winner. The cases correspond to the placement of the four private axes.

**Theorem 1.5 (Weight of three distinct axes).**

Lean statement: `D5/S3/Combinatorics/Polycubes/ThresholdComplementRows.triple_weight`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/ThresholdComplementRows.triple_weight` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The weight of a row of three distinct axes is the sum of their weights.

**Theorem 1.6 (Minimal winners of size three).**

Lean statement: `D5/S3/Combinatorics/Polycubes/ThresholdComplementRows.winner_of_triple_weight`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/ThresholdComplementRows.winner_of_triple_weight` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If all sets of size at most two lose, every winning row on three distinct axes is minimal.

**Theorem 1.7 (A two-axis winner obstructs a larger companion).**

Lean statement: `D5/S3/Combinatorics/Polycubes/ThresholdComplementRows.two_axis_row_pair_obstruction`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/ThresholdComplementRows.two_axis_row_pair_obstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A complete two-change listing cannot contain two complementary minimal winners and two further minimal winners that share one axis when one of the further winners has two axes and the other has more than two. Both further rows are distinct from the anchor containing the shared axis.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/ThresholdComplementRows.complementary_boundary_obstruction`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/ThresholdComplementRows.covering_anchors_avoid_three_incomparable`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/ThresholdComplementRows.minimal_same_of_subset`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/ThresholdComplementRows.towardComplement`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/ThresholdComplementRows.triple_weight`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/ThresholdComplementRows.two_axis_row_pair_obstruction`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/ThresholdComplementRows.winner_of_triple_weight`
- Dependency: [D5/S3/Combinatorics/Polycubes/IntervalRowFiber](IntervalRowFiber.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/IntervalThresholdObstruction](IntervalThresholdObstruction.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdPairCarriers](ThresholdPairCarriers.md)
