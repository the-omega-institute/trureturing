# A threshold obstruction to two-change row orders

## Abstract

Three one-axis winning extensions impose a necessary condition on row orders.

**Theorem 1.1 (Restriction can only remove membership changes).**

Lean statement: `D5/S3/Combinatorics/Polycubes/IntervalThresholdObstruction.restrict_changes`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/IntervalThresholdObstruction.restrict_changes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a Boolean column on a nonempty finite row order, each adjacent change in a strictly increasing subsequence contains a full-order change in its own interval. Thus the subsequence has at most as many changes as the original order.

**Theorem 1.2 (A winning coalition contains a minimal winner).**

Lean statement: `D5/S3/Combinatorics/Polycubes/IntervalThresholdObstruction.minimal_inside`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/IntervalThresholdObstruction.minimal_inside` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finite numbered axis set with natural weights and quota, every winning subset contains a winning subset all of whose proper subsets lose.

**Definition 1.3 (Winning sets).**

Lean statement: `D5/S3/Combinatorics/Polycubes/IntervalThresholdObstruction.winning`

*Formalization.* `D5/S3/Combinatorics/Polycubes/IntervalThresholdObstruction.winning` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A set wins when the sum of its nonnegative weights meets the quota.

**Definition 1.4 (Minimal winning sets).**

Lean statement: `D5/S3/Combinatorics/Polycubes/IntervalThresholdObstruction.minimalWinner`

*Formalization.* `D5/S3/Combinatorics/Polycubes/IntervalThresholdObstruction.minimalWinner` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A set is a minimal winner if it wins and every proper subset loses.

**Theorem 1.5 (Three one-axis extensions force three changes).**

Lean statement: `D5/S3/Combinatorics/Polycubes/IntervalThresholdObstruction.threshold_three_extensions_obstruct_two_changes`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/IntervalThresholdObstruction.threshold_three_extensions_obstruct_two_changes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix nonnegative integer weights and a common quota. Let X be losing and let three distinct axes outside X each make it win when adjoined separately. If a minimal winner contains all three axes, then in any listing of all minimal winners at least one of the three membership columns changes at least three times. Repetitions in the listing are allowed.

Each one-axis extension contains a minimal winner that includes its new axis. In the three selected columns these winners restrict to the three singleton rows. The winner containing all three axes gives the all-ones row. Restrict the given listing to these four rows in their original order. Each change in the restriction needs a change between two consecutive retained rows, and those intervals of edges are disjoint.

Suppose that each of the three columns changes at most twice on the line. Closing the restricted order to a circle adds at most one change and gives an even count, which must then be at most two. Each column of the four-row restriction has two ones, which must be cyclic neighbors under this bound. The all-ones row would need three distinct neighbors, so some column has at least three changes even on the original line. This gives a necessary condition for a two-change order. Other obstructions to that order can remain when this configuration is absent.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/IntervalThresholdObstruction.minimalWinner`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/IntervalThresholdObstruction.minimal_inside`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/IntervalThresholdObstruction.restrict_changes`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/IntervalThresholdObstruction.threshold_three_extensions_obstruct_two_changes`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/IntervalThresholdObstruction.winning`
- Dependency: [D5/S3/Combinatorics/Polycubes/IntervalRowFiber](IntervalRowFiber.md)
