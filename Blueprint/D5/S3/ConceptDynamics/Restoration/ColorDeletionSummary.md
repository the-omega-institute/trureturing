# Color summaries after one deletion

## Abstract

After one position is deleted, identifying a uniquely forced second color needs at most two messages if the encoder knows the deletion and at most three if it does not. Both bounds are attained at every size from six onward under the stated fiber caps.

Every color class of the original finite carrier has size at most the carrier size minus four. A union of two distinct color classes has size at most the carrier size minus two. After deleting a position, a query color reserves one remaining position of that color. A legal second position is distinct from the reserved position, survives the deletion, and avoids the forbidden color for the deletion. The decoder sees the deleted position and returns the second color if it is unique, or none if it is ambiguous. Recovery is required only when a legal pair exists.

**Theorem 1.1 (Sufficient message budgets).**

Lean statement: `D5/S3/ConceptDynamics/Restoration/ColorDeletionSummary.summary_budgets`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Restoration/ColorDeletionSummary.summary_budgets` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the answer is unique, the query color occurs once after deletion. The forbidden and answer colors each occur at least twice and account for all other surviving positions. The post-deletion singleton bit therefore suffices when the encoder sees the deletion.

An encoder that sends first can distinguish the original colors when there are at most three. With more than three original colors, a unique answer requires deleting an original singleton color, and the query color is also an original singleton. In this case the original singleton bit suffices.

**Theorem 1.2 (Five positions).**

Lean statement: `D5/S3/ConceptDynamics/Restoration/ColorDeletionSummary.small_budgets`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Restoration/ColorDeletionSummary.small_budgets` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At size five, original multiplicity at most one per color suffices to make all answers on legal inputs ambiguous. In either timing model a budget is feasible exactly when it has at least one message.

**Theorem 1.3 (Sharpness from six positions onward).**

Lean statement: `D5/S3/ConceptDynamics/Restoration/ColorDeletionSummary.sharp_budgets`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Restoration/ColorDeletionSummary.sharp_budgets` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A coloring on any size at least six with class sizes given by the size minus four, two, and two attains both bounds. The designated class of size equal to the carrier size minus four is forbidden at every deletion. Deleting one of the two positions of either nonforbidden class makes that class uniquely answered, while the other two queries stay legal and ambiguous. Thus each nonforbidden color must be distinguishable from both others by an encoder that sends first.

## References

- Truth anchor: `D5/S3/ConceptDynamics/Restoration/ColorDeletionSummary.sharp_budgets`
- Truth anchor: `D5/S3/ConceptDynamics/Restoration/ColorDeletionSummary.small_budgets`
- Truth anchor: `D5/S3/ConceptDynamics/Restoration/ColorDeletionSummary.summary_budgets`
