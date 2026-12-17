# The integral majority cocycle

## Abstract

For n ≥ 5 and the even seam, the integral majority cocycle has unit value on the meeting prism.

**Definition 1.1 (Majority cocycle on the even seam).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionCocycle.majorityCocycle`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionCocycle.majorityCocycle` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The signed integral majority evaluation is alternating, vanishes on repeated columns, and is closed on tetrahedral faces when the seam is even.

**Theorem 1.2 (Unit value on the prism).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionCocycle.meetingCycleValue_majorityCocycle`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionCocycle.meetingCycleValue_majorityCocycle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The majority cocycle evaluates to one on the oriented meeting prism.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionCocycle.majorityCocycle`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionCocycle.meetingCycleValue_majorityCocycle`
- Dependency: [D5/S3/Combinatorics/Graph/LadderCut/FourDeletionCocyclePrism](FourDeletionCocyclePrism.md)
