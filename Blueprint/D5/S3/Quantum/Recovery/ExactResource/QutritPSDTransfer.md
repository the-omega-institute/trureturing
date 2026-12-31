# Positive-semidefinite qutrit support transfer

## Abstract

QutritPSDTransfer

The universal qutrit incoherent Kraus upper-bound argument uses a removable genuine positive-semidefinite rank-one component on an overlap. These results prove the exact local matrix step through spectral Gram factorization, matrix-image rank-nullity, unit preimage normalization and a complementary orthogonal projection. No rank reduction or feasibility conclusion is assumed.

**Theorem 1.1 (Actual PSD residual after removal of a unit-preimage outer product).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QutritPSDTransfer.gram_sub_outer_psd`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QutritPSDTransfer.gram_sub_outer_psd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The complementary projection is Hermitian idempotent, so the residual matrix is a genuine Gram matrix of the projected factor.

**Theorem 1.2 (Rank-two image meets a prescribed coordinate hyperplane).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QutritPSDTransfer.range_zero_coordinate`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QutritPSDTransfer.range_zero_coordinate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Rank-nullity in the actual finite matrix image yields a nonzero image vector vanishing on any one given coordinate.

**Theorem 1.3 (Exact spectral Gram factorization of any positive-semidefinite qutrit block).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QutritPSDTransfer.psd_gram_factor`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QutritPSDTransfer.psd_gram_factor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The spectral theorem and square roots of nonnegative eigenvalues give an actual matrix Gram factor.

**Theorem 1.4 (Nonzero rank-one transfer on a two-coordinate overlap).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QutritPSDTransfer.psd_rank_two_transfer`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QutritPSDTransfer.psd_rank_two_transfer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every actual PSD qutrit block of rank at least two admits nonzero rank-one removal vanishing on a prescribed missing coordinate, with PSD residual.

**Theorem 1.5 (Nonzero rank-one transfer on a one-coordinate overlap).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QutritPSDTransfer.psd_rank_three_transfer`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QutritPSDTransfer.psd_rank_three_transfer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every full-rank PSD qutrit block admits removal supported exclusively on a prescribed single coordinate, with PSD residual.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QutritPSDTransfer.gram_sub_outer_psd`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QutritPSDTransfer.psd_gram_factor`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QutritPSDTransfer.psd_rank_three_transfer`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QutritPSDTransfer.psd_rank_two_transfer`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QutritPSDTransfer.range_zero_coordinate`
