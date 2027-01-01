# Finite PSD Gram recovery and irrational obstruction

## Abstract

NineCpsdRecovery

This module recovers the actual common support and all required weighted square identities from the six explicit conditions of the literal nine-outcome trace Gram. No invertibility is assumed: spectral conjugation, zero-row support removal, and the inverse diagonal give five finite idempotents and a nonzero support idempotent. Their integer traces rule out an irrational parameter in every finite real PSD realization. The topological limiting argument and exact rational Gram rank lower bound are separate from this module.

**Theorem 1.1 (Zero trace psd).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdRecovery.zeroTracePsd`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdRecovery.zeroTracePsd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Zero trace between actual real PSD matrices implies their matrix product is zero.

**Theorem 1.2 (Gram zero relation).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdRecovery.gramZeroRelation`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdRecovery.gramZeroRelation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A zero quadratic form of the literal trace Gram implies the corresponding actual symmetric matrix combination is zero.

**Theorem 1.3 (Inverse diagonal mul).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdRecovery.inverseDiagonal_mul`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdRecovery.inverseDiagonal_mul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The inverse diagonal times the original diagonal is exactly the nonzero-support projection.

**Theorem 1.4 (Inverse diagonal comm).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdRecovery.inverseDiagonal_comm`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdRecovery.inverseDiagonal_comm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Commutation with the diagonal implies commutation with its inverse diagonal, even at zero entries.

**Theorem 1.5 (Support diagonal fix).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdRecovery.supportDiagonal_fix`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdRecovery.supportDiagonal_fix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The nonzero-support projection fixes a matrix whose rows vanish on the zero coordinates.

**Theorem 1.6 (Normalized diagonal idempotent).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdRecovery.normalizedDiagonalIdempotent`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdRecovery.normalizedDiagonalIdempotent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Normalize a matrix satisfying both square relations to an actual idempotent by the inverse diagonal.

**Theorem 1.7 (Zero row of square).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdRecovery.zeroRowOfSquare`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdRecovery.zeroRowOfSquare` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Symmetry and the square relation force every zero diagonal coordinate to have an entirely zero matrix row.

**Theorem 1.8 (Diagonal idempotent).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdRecovery.diagonalIdempotent`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdRecovery.diagonalIdempotent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The diagonal normalization is idempotent even without assuming invertibility or any support input.

**Theorem 1.9 (Support diagonal idem).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdRecovery.supportDiagonal_idem`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdRecovery.supportDiagonal_idem` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The diagonal nonzero-support matrix is idempotent.

**Theorem 1.10 (Support diagonal trace pos).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdRecovery.supportDiagonal_trace_pos`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdRecovery.supportDiagonal_trace_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The nonzero-support trace is strictly positive whenever the diagonal is nonzero.

**Theorem 1.11 (Irrational idempotent support).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdRecovery.irrationalIdempotentSupport`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdRecovery.irrationalIdempotentSupport` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Five actual idempotents cannot satisfy the weighted irrational scalar sum on any idempotent of positive trace.

**Theorem 1.12 (Weighted nonzero support impossible).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdRecovery.weightedNonzeroSupportImpossible`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdRecovery.weightedNonzeroSupportImpossible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Spectral conjugation of an arbitrary nonzero Hermitian common support, including singular matrices, reduces five square relations to the irrational trace obstruction.

**Theorem 1.13 (Part0 comb).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdRecovery.part0_comb`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdRecovery.part0_comb` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal nine-coordinate first partition vector combines exactly to its two factors.

**Theorem 1.14 (Part1 comb).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdRecovery.part1_comb`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdRecovery.part1_comb` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first binary partition difference combines exactly to the difference of the two binary sums.

**Theorem 1.15 (Part2 comb).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdRecovery.part2_comb`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdRecovery.part2_comb` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The second binary partition difference combines exactly to its two binary sums.

**Theorem 1.16 (Part3 comb).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdRecovery.part3_comb`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdRecovery.part3_comb` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The ternary partition difference combines exactly to the first binary sum minus its three factors.

**Theorem 1.17 (Weighted comb).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdRecovery.weighted_comb`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdRecovery.weighted_comb` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal nine-coordinate weighted relation is the exact weighted sum minus the scaled first partition.

**Theorem 1.18 (Comb trace square).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdRecovery.comb_trace_square`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdRecovery.comb_trace_square` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The trace square of any actual nine-factor combination is exactly its polynomial Gram quadratic form.

**Theorem 1.19 (Gram forces rational).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdRecovery.gramForcesRational`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdRecovery.gramForcesRational` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every finite real PSD realization of the actual nine-by-nine Gram satisfying the six explicit Gram conditions has rational parameter, including singular common support.

## References

- Truth anchor: `D5/S3/QuadraticForms/NineCpsdRecovery.comb_trace_square`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdRecovery.diagonalIdempotent`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdRecovery.gramForcesRational`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdRecovery.gramZeroRelation`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdRecovery.inverseDiagonal_comm`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdRecovery.inverseDiagonal_mul`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdRecovery.irrationalIdempotentSupport`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdRecovery.normalizedDiagonalIdempotent`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdRecovery.part0_comb`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdRecovery.part1_comb`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdRecovery.part2_comb`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdRecovery.part3_comb`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdRecovery.supportDiagonal_fix`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdRecovery.supportDiagonal_idem`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdRecovery.supportDiagonal_trace_pos`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdRecovery.weightedNonzeroSupportImpossible`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdRecovery.weighted_comb`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdRecovery.zeroRowOfSquare`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdRecovery.zeroTracePsd`
- Dependency: [D5/S3/QuadraticForms/NineCpsdWeightedPair](NineCpsdWeightedPair.md)
