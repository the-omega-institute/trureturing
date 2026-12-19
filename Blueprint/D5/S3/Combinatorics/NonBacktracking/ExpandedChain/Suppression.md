# Degree-two continuation

## Abstract

A dart continues along the unique nonreversing edge at a degree-two head. A branch is a vertex of degree at least three.

**Definition 1.1 (The partial continuation bijection).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Suppression.continuation`

*Formalization.* `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Suppression.continuation` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Darts arriving at degree-two vertices biject with darts departing from them. Its inverse reverses the dart, continues through the degree-two vertex, and reverses the result.

**Theorem 1.2 (Every dart reaches a branch).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Suppression.advance_hits_branch`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Suppression.advance_hits_branch` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose the finite simple graph is connected, has minimum degree two and has a branch. Then iterating degree-two continuation from any dart reaches a branch head. Finiteness makes continuation surjective on the trapped darts. Their tails would contain both neighbors of each tail and thereby contain the branch.

**Theorem 1.3 (The degree excess bounds the branch count).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Suppression.branch_card_bounds`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Suppression.branch_card_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the minimum degree is two or greater and there are more edges than vertices, the number of branches lies between one and twice the edge surplus, inclusive.

## References

- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Suppression.advance_hits_branch`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Suppression.branch_card_bounds`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Suppression.continuation`
