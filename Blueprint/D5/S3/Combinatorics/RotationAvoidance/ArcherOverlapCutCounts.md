# Counting overlap cut triples

## Abstract

Two restrictions on three increasing cuts give the overlap counts for the decreasing triple and quadruple tests.

**Definition 1.1 (Increasing cut triple).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCutCounts.CutTriple`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCutCounts.CutTriple` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A cut triple is an order embedding from the three-element chain into the chain of n zero-based labels.

**Definition 1.2 (Positive cut value).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCutCounts.cut`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCutCounts.cut` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Add one to an embedding entry to read its cut as a value between one and n.

**Definition 1.3 (Cuts that survive the triple test).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCutCounts.SurvivesThree`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCutCounts.SurvivesThree` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The final cut is n and the second cut is one greater than the first.

**Definition 1.4 (Cuts ending below n).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCutCounts.EndsBelow`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCutCounts.EndsBelow` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The final positive cut is strictly below n, so all three positive cuts lie between one and n - 1.

**Definition 1.5 (A gap between cuts).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCutCounts.HasGap`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCutCounts.HasGap` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

At least one pair of neighboring cuts differs by more than one.

**Definition 1.6 (Cuts that meet the quadruple test).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCutCounts.ContainsFour`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCutCounts.ContainsFour` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The final cut is strictly below n and there is a gap between neighboring cuts.

**Definition 1.7 (Consecutive cuts).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCutCounts.Consecutive`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCutCounts.Consecutive` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each cut after the first is one greater than its predecessor.

**Definition 1.8 (Indexing the triples that survive).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCutCounts.survivesThreeEquiv`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCutCounts.survivesThreeEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The first zero-based entry gives a bijection with the chain of size n - 2. The second entry is one greater and the final entry is n - 1.

**Definition 1.9 (Removing the largest possible cut).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCutCounts.endsBelowEquiv`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCutCounts.endsBelowEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Triples whose final positive cut is below n correspond bijectively to all triples for size n - 1. The embedding entries keep the same values in the smaller target chain.

**Definition 1.10 (Nonconsecutive triples below n).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCutCounts.containsFourEquiv`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCutCounts.containsFourEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Triples that satisfy the quadruple test correspond bijectively to nonconsecutive triples for size n - 1. In the smaller chain, a gap is equivalent to failure of consecutiveness.

**Definition 1.11 (Indexing consecutive triples below n).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCutCounts.consecutiveBelowEquiv`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCutCounts.consecutiveBelowEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The first zero-based entry of a consecutive triple for size n - 1 gives a bijection with the chain of size n - 3. This entry determines the other two by successive increments.

**Theorem 1.12 (Number of triples that survive).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCutCounts.card_survivesThree`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCutCounts.card_survivesThree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every natural n there are n - 2 triples whose final cut is n and whose second cut is one greater than the first. This uses natural-number subtraction.

**Theorem 1.13 (Number of triples that meet the quadruple test).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCutCounts.card_containsFour`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCutCounts.card_containsFour` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every natural n the count is C(n - 1, 3) - (n - 3). An increasing triple in the smaller chain is a three-element subset, and n - 3 such subsets are consecutive. Subtraction is in the natural numbers.

**Theorem 1.14 (Transfer of the triple count).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCutCounts.transfer_survivesThree`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCutCounts.transfer_survivesThree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Given a bijection from cut triples to a type and a predicate on that type, assume the predicate holds on the image of a triple exactly when that triple survives. Then exactly n - 2 elements satisfy the predicate.

**Theorem 1.15 (Transfer of the quadruple count).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCutCounts.transfer_containsFour`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCutCounts.transfer_containsFour` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Given a bijection from cut triples to a type and a predicate on that type, assume the predicate holds on the image of a triple exactly when that triple ends below n and has a gap. Then C(n - 1, 3) - (n - 3) elements satisfy the predicate.

## References

- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCutCounts.Consecutive`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCutCounts.ContainsFour`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCutCounts.CutTriple`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCutCounts.EndsBelow`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCutCounts.HasGap`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCutCounts.SurvivesThree`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCutCounts.card_containsFour`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCutCounts.card_survivesThree`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCutCounts.consecutiveBelowEquiv`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCutCounts.containsFourEquiv`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCutCounts.cut`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCutCounts.endsBelowEquiv`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCutCounts.survivesThreeEquiv`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCutCounts.transfer_containsFour`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCutCounts.transfer_survivesThree`
