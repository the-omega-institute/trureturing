# Weighted defect of four contractive phases

## Abstract

Four matrix contraction inequalities control two weighted cross terms.

**Theorem 1.1 (Forward and reverse cross terms).**

Lean statement: `D5/S3/Quantum/BlockNorm/FourPhaseWeightedDefect.weighted_defect_of_four_phases`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/BlockNorm/FourPhaseWeightedDefect.weighted_defect_of_four_phases` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose C + W, C minus W, C + iW, and C minus iW have Euclidean operator norm at most one. Let D be the common diagonal defect I minus the two Gram matrices, and let B be the cross term C-adjoint times W. For any positive definite upper bound E on D, the sum of B E-inverse B-adjoint and B-adjoint E-inverse B is bounded above by D. For each opposite pair of phases, a real change of basis gives a positive block matrix. Its Schur complement uses E. Averaging the two resulting bounds cancels the pure cross squares.

## References

- Truth anchor: `D5/S3/Quantum/BlockNorm/FourPhaseWeightedDefect.weighted_defect_of_four_phases`
