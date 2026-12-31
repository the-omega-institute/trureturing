# Rational Gram normalization and exact rank inflation

## Abstract

RationalGramAnchor

The real rank-bounded chordal and cycle completion theorems use a common real Gram space. Rational entries introduce a different arithmetic rank problem. This native module establishes the normalized unit-anchor reduction for every finite mask, using actual matrix rank, exact rational entries and real positive-semidefinite matrices. It proves the exact three-vertex path separation; it does not formalize the higher-rank Meyer and Hasse local-global classification.

**Theorem 1.1 (Separated anchor adds one rank).**

Lean statement: `D5/S3/QuadraticForms/RationalGramAnchor.separated_rank`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/RationalGramAnchor.separated_rank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The range of the separated block is linearly equivalent to the product of the anchor coordinate and the range of the original matrix.

**Theorem 1.2 (Anchor Schur augmentation adds one rank).**

Lean statement: `D5/S3/QuadraticForms/RationalGramAnchor.attach_rank`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/RationalGramAnchor.attach_rank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two triangular determinant-one transformations give the exact rank equality for arbitrary fields.

**Theorem 1.3 (Actual PSD equivalent to Schur positivity).**

Lean statement: `D5/S3/QuadraticForms/RationalGramAnchor.attach_psd_iff`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/RationalGramAnchor.attach_psd_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The pinned Mathlib positive-head block theorem removes the unit anchor.

**Theorem 1.4 (Rational normalization has exact rank shift).**

Lean statement: `D5/S3/QuadraticForms/RationalGramAnchor.unitAttach_rank`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/RationalGramAnchor.unitAttach_rank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Invertible diagonal scaling followed by anchor attachment preserves the old rank and adds exactly one.

**Theorem 1.5 (All augmented diagonals equal one).**

Lean statement: `D5/S3/QuadraticForms/RationalGramAnchor.unitAttach_diag`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/RationalGramAnchor.unitAttach_diag` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The stereographic rational coefficients give a unit vector over any original diagonal d with d+1 nonzero.

**Theorem 1.6 (Normalized Gram positivity equivalence).**

Lean statement: `D5/S3/QuadraticForms/RationalGramAnchor.unitAttach_psd_iff`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/RationalGramAnchor.unitAttach_psd_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Invertible diagonal congruence and the actual Schur complement preserve and reflect PSD.

**Theorem 1.7 (Recovery inverts normalized attachment).**

Lean statement: `D5/S3/QuadraticForms/RationalGramAnchor.recover_unitAttach`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/RationalGramAnchor.recover_unitAttach` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Subtract the anchor outer product and undo the diagonal congruence to recover the full original Gram.

**Theorem 1.8 (Attachment inverts every properly anchored table).**

Lean statement: `D5/S3/QuadraticForms/RationalGramAnchor.unitAttach_recover`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/RationalGramAnchor.unitAttach_recover` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every table with the exact anchor row, column and diagonal is recovered without losing unspecified entries.

**Theorem 1.9 (Recovery removes exactly one rank).**

Lean statement: `D5/S3/QuadraticForms/RationalGramAnchor.recover_rank`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/RationalGramAnchor.recover_rank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact inverse reconstruction and rank-shift identity prove the rank equality for arbitrary fields of characteristic zero.

**Theorem 1.10 (Every original observed overlap is preserved and reflected).**

Lean statement: `D5/S3/QuadraticForms/RationalGramAnchor.unitAttach_mask_iff`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/RationalGramAnchor.unitAttach_mask_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The nonzero diagonal scales give exact equivalence of arbitrary pair masks, including retained and unretained entries.

**Theorem 1.11 (Rational lifted table is PSD exactly when original is).**

Lean statement: `D5/S3/QuadraticForms/RationalGramAnchor.rational_unitAttach_psd_iff`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/RationalGramAnchor.rational_unitAttach_psd_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The rational entrywise casts commute with rational anchor attachment; actual real Matrix.PosSemidef is used.

**Theorem 1.12 (Full rational completion equivalence at exact rank shift).**

Lean statement: `D5/S3/QuadraticForms/RationalGramAnchor.masked_completion_rank_iff`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/RationalGramAnchor.masked_completion_rank_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For arbitrary finite masks containing all diagonals, the original rational PSD completion of rank at most k exists iff a literal normalized rational anchor extension of rank at most k+1 exists. Exact inverse maps preserve every observed entry. No chordality, nonsingularity or factor width premise is substituted.

**Theorem 1.13 (The diagonal requirements one and two force rational rank two).**

Lean statement: `D5/S3/QuadraticForms/RationalGramAnchor.rational_two_diag_rank`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/RationalGramAnchor.rational_two_diag_rank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Any rational PSD Gram satisfying both diagonal values has nonzero determinant, since rank one would require a rational square root of two.

**Theorem 1.14 (The literal path edges are zero and one third).**

Lean statement: `D5/S3/QuadraticForms/RationalGramAnchor.path_literal_edges`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/RationalGramAnchor.path_literal_edges` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The normalized anchor applied to diagonal one and two produces exactly these two prescribed correlations.

**Theorem 1.15 (No rank-two rational correlation completion of this path).**

Lean statement: `D5/S3/QuadraticForms/RationalGramAnchor.path_no_rational_rank_two`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/RationalGramAnchor.path_no_rational_rank_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The full mask equivalence would recover a rank-one rational Gram with diagonal one and two, contradicted by irrationality.

**Theorem 1.16 (A rational PSD rank-three correlation completion exists).**

Lean statement: `D5/S3/QuadraticForms/RationalGramAnchor.path_rational_rank_three`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/RationalGramAnchor.path_rational_rank_three` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Normalize the actual rational two-by-two diagonal Gram to construct the full three-by-three correlation matrix.

**Theorem 1.17 (The same path has real minimum rank two).**

Lean statement: `D5/S3/QuadraticForms/RationalGramAnchor.path_real_rank_exact`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/RationalGramAnchor.path_real_rank_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An actual real rank-one parent Gram with off-diagonal square root of two gives a PSD unit-diagonal rank-two witness; the two orthogonal vertices force rank at least two.

## References

- Truth anchor: `D5/S3/QuadraticForms/RationalGramAnchor.attach_psd_iff`
- Truth anchor: `D5/S3/QuadraticForms/RationalGramAnchor.attach_rank`
- Truth anchor: `D5/S3/QuadraticForms/RationalGramAnchor.masked_completion_rank_iff`
- Truth anchor: `D5/S3/QuadraticForms/RationalGramAnchor.path_literal_edges`
- Truth anchor: `D5/S3/QuadraticForms/RationalGramAnchor.path_no_rational_rank_two`
- Truth anchor: `D5/S3/QuadraticForms/RationalGramAnchor.path_rational_rank_three`
- Truth anchor: `D5/S3/QuadraticForms/RationalGramAnchor.path_real_rank_exact`
- Truth anchor: `D5/S3/QuadraticForms/RationalGramAnchor.rational_two_diag_rank`
- Truth anchor: `D5/S3/QuadraticForms/RationalGramAnchor.rational_unitAttach_psd_iff`
- Truth anchor: `D5/S3/QuadraticForms/RationalGramAnchor.recover_rank`
- Truth anchor: `D5/S3/QuadraticForms/RationalGramAnchor.recover_unitAttach`
- Truth anchor: `D5/S3/QuadraticForms/RationalGramAnchor.separated_rank`
- Truth anchor: `D5/S3/QuadraticForms/RationalGramAnchor.unitAttach_diag`
- Truth anchor: `D5/S3/QuadraticForms/RationalGramAnchor.unitAttach_mask_iff`
- Truth anchor: `D5/S3/QuadraticForms/RationalGramAnchor.unitAttach_psd_iff`
- Truth anchor: `D5/S3/QuadraticForms/RationalGramAnchor.unitAttach_rank`
- Truth anchor: `D5/S3/QuadraticForms/RationalGramAnchor.unitAttach_recover`
