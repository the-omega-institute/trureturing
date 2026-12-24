# Finite Gram realization and Schur rank

## Abstract

Finite Gram realization and the Schur rank formula apply to both cycle constructions.

**Theorem 1.1 (Realize a Gram matrix at its rank).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/CycleGramSupport.gram_realization`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/CycleGramSupport.gram_realization` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A finite complex matrix is a Gram matrix in dimension n exactly when it is positive semidefinite with rank at most n. The columns of a positive semidefinite factor span a space of dimension equal to the matrix rank. Orthonormal coordinates on that span and zero padding produce a realization.

**Theorem 1.2 (Rank after Schur elimination).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/CycleGramSupport.rank_fromBlocks_schur`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/CycleGramSupport.rank_fromBlocks_schur` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a square block matrix over a field with invertible leading block B and off-diagonal blocks E and F, invertible triangular factors preserve rank. The reduced block diagonal matrix contributes the size of B and the rank of the Schur complement A − F B⁻¹ E.

## References

- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/CycleGramSupport.gram_realization`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/CycleGramSupport.rank_fromBlocks_schur`
