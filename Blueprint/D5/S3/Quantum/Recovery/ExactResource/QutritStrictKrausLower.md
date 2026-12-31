# Exact qutrit strictly incoherent Kraus witness

## Abstract

QutritStrictKrausLower

The strictly incoherent branch of Qiao et al.'s qutrit upper-bound question is answered by twelve in the accompanying written proof. This module proves an explicit physical Choi matrix has strictly incoherent Kraus rank exactly twelve, including both the actual arbitrary-width lower bound and a literal twelve-factor representation. The universal upper rank reduction for every strictly incoherent channel remains in the written proof.

**Theorem 1.1 (Actual permutation-private Choi entries).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QutritStrictKrausLower.private_entry`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QutritStrictKrausLower.private_entry` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each off-diagonal on a permutation support is carried by only that one embedded three-coordinate block.

**Theorem 1.2 (Strictly incoherent nonsingleton factor groups are disjoint).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QutritStrictKrausLower.group_private`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QutritStrictKrausLower.group_private` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two supported positions determine the full permutation, and every factor obeying the actual strict row and column condition belongs to at most one such permutation group.

**Theorem 1.3 (Nonreal triple product forces two factors per block).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QutritStrictKrausLower.group_at_least_two`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QutritStrictKrausLower.group_at_least_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The three private block entries have a nonzero imaginary triple product, whereas any one-factor triple product is real. Each group of factors of the actual Choi matrix therefore contains at least two elements.

**Theorem 1.4 (Every strictly incoherent factorization needs twelve factors).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QutritStrictKrausLower.actualStrict_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QutritStrictKrausLower.actualStrict_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The six disjoint permutation-factor groups force the lower bound twelve for any finite factor index type of a strict Kraus representation of the literal Choi matrix.

**Theorem 1.5 (Exact two-vector positive block factorization).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QutritStrictKrausLower.local_factorization`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QutritStrictKrausLower.local_factorization` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two exact real diagonal masses involving square root thirteen and the explicit complex vectors give the shifted block entrywise as a Gram sum of two vectors.

**Theorem 1.6 (All diagonal transfers preserve the actual Choi matrix).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QutritStrictKrausLower.altered_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QutritStrictKrausLower.altered_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal six shifted blocks have exactly the same embedded Choi sum as the initial blocks.

**Theorem 1.7 (Exact output partial trace is identity).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QutritStrictKrausLower.strict_trace`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QutritStrictKrausLower.strict_trace` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The Choi witness satisfies the trace-preserving marginal exactly, not merely numerically.

**Theorem 1.8 (Twelve literal strictly incoherent factors attain the lower bound).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QutritStrictKrausLower.actualStrict_exists`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QutritStrictKrausLower.actualStrict_exists` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two concrete factors on each of the six permutation supports produce the actual trace-preserving Choi matrix and obey every strict row and column support condition.

**Theorem 1.9 (Strict witness is positive semidefinite).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QutritStrictKrausLower.strict_psd`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QutritStrictKrausLower.strict_psd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual concrete factors give positive semidefiniteness of the actual complex matrix by the matrix Gram theorem.

**Theorem 1.10 (The prior normalized IO witness is positive semidefinite).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QutritStrictKrausLower.io_psd`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QutritStrictKrausLower.io_psd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The normalized twenty-seven-factor IO witness from the supplier is likewise positive semidefinite by its literal finite Gram representation.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QutritStrictKrausLower.actualStrict_exists`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QutritStrictKrausLower.actualStrict_lower`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QutritStrictKrausLower.altered_sum`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QutritStrictKrausLower.group_at_least_two`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QutritStrictKrausLower.group_private`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QutritStrictKrausLower.io_psd`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QutritStrictKrausLower.local_factorization`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QutritStrictKrausLower.private_entry`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QutritStrictKrausLower.strict_psd`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QutritStrictKrausLower.strict_trace`
- Dependency: [D5/S3/Quantum/Recovery/ExactResource/QutritKrausSupport](QutritKrausSupport.md)
