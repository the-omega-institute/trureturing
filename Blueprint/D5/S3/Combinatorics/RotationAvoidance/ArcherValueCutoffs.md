# Successor cutoffs for two increasing value intervals

## Abstract

Runs of low and high values, together with the return edge, determine the decreasing patterns of lengths three and four in a value shuffle.

**Definition 1.1 (Low and high positions).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherValueCutoffs.valueIntervalSide`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherValueCutoffs.valueIntervalSide` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A position has side zero when its label is strictly below the value cut and side one when its label is at or above the cut. Call these positions low and high, respectively.

**Definition 1.2 (An edge between specified sides).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherValueCutoffs.OrdinaryValueIntervalEdge`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherValueCutoffs.OrdinaryValueIntervalEdge` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

An ordinary edge starts at a position before the last and joins it to the next position. Its type gives the sides of its source and destination in that order.

**Definition 1.3 (A long low run after a high position).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherValueCutoffs.HasNoninitialLongLowRun`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherValueCutoffs.HasNoninitialLongLowRun` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Some adjacent pair of low positions has a high position earlier in the word. A terminal low run qualifies when it has length at least two and follows a high position.

**Definition 1.4 (A long high run before a later high run).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherValueCutoffs.HasNonfinalLongHighRun`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherValueCutoffs.HasNonfinalLongHighRun` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Some adjacent pair of high positions is followed by a low position and then a high position. The low position separates the run containing the pair from a later high run.

**Theorem 1.5 (The two types of ordinary decreasing triples).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherValueCutoffs.decreasing_ordinary_valueInterval_triple_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherValueCutoffs.decreasing_ordinary_valueInterval_triple_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume each value interval appears in increasing order, and let a, b, c be three nonfinal positions. Their source labels increase and their successor labels decrease in that order exactly in two cases. Their edge types are low-to-high, low-to-low, high-to-low with a and c before b, or low-to-high, high-to-high, high-to-low with b before both a and c.

**Theorem 1.6 (Runs that give an ordinary decreasing triple).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherValueCutoffs.exists_decreasing_ordinary_valueInterval_triple_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherValueCutoffs.exists_decreasing_ordinary_valueInterval_triple_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In a value shuffle beginning at zero, a triple of ordinary edges with increasing source labels and decreasing successor labels exists exactly when there is a long low run after a high position or a long high run before a later high run. The adjacent pair inside the long run supplies the middle edge of the triple.

**Theorem 1.7 (Exact cutoff for decreasing triples).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherValueCutoffs.avoidsDecreasing_three_valueInterval_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherValueCutoffs.avoidsDecreasing_three_valueInterval_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In a value shuffle beginning at zero, the successor permutation has a one-line decreasing triple exactly when there is a long low run after a high position, a long high run before a later high run, or both the last label is high and an ordinary high-to-low edge exists. The criteria also apply when one side of the cut is empty.

**Theorem 1.8 (Exact cutoff for decreasing quadruples).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherValueCutoffs.avoidsDecreasing_four_valueInterval_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherValueCutoffs.avoidsDecreasing_four_valueInterval_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In a value shuffle beginning at zero, the successor permutation has a one-line decreasing quadruple exactly when the last label is high and either of the two long-run conditions holds. The three ordinary edges come from the run condition, and the final edge returns to zero.

## References

- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherValueCutoffs.HasNonfinalLongHighRun`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherValueCutoffs.HasNoninitialLongLowRun`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherValueCutoffs.OrdinaryValueIntervalEdge`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherValueCutoffs.avoidsDecreasing_four_valueInterval_iff`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherValueCutoffs.avoidsDecreasing_three_valueInterval_iff`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherValueCutoffs.decreasing_ordinary_valueInterval_triple_iff`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherValueCutoffs.exists_decreasing_ordinary_valueInterval_triple_iff`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherValueCutoffs.valueIntervalSide`
- Dependency: [D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge](ArcherRootedCycleBridge.md)
