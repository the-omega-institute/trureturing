# Balanced Markov Gram fibers and exact spectral transport

## Abstract

BalancedMarkovGram

This module formalizes the actual reusable balanced coefficient operator, complete symmetric PSD row-stochastic observation-fiber equivalence, spectral eigenvector and rank transfer, strictly positive doubly stochastic rational/real factors and conditional reversible root/mixing proofs. It consumes the actual PositiveCollisionGram and RationalGramAnchor suppliers. Graph degree/girth, arbitrary rational positive-sum-of-squares factor existence, general spectral square-root existence, and entropy inequalities are separate written theorem components.

**Theorem 1.1 (Balanced coefficient columns have prescribed total).**

Lean statement: `D5/S3/QuadraticForms/BalancedMarkovGram.table_col_sum`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/BalancedMarkovGram.table_col_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each disjoint gadget column sums to the common coefficient sum.

**Theorem 1.2 (Disjoint gadget columns have equal squared norm).**

Lean statement: `D5/S3/QuadraticForms/BalancedMarkovGram.table_gram`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/BalancedMarkovGram.table_gram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual rectangular table has T transpose T equal to one scalar times identity.

**Theorem 1.3 (Balanced table annihilates uniform direction).**

Lean statement: `D5/S3/QuadraticForms/BalancedMarkovGram.table_transpose_ones`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/BalancedMarkovGram.table_transpose_ones` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Zero coefficient sum yields exact perpendicularity to the all-ones vector.

**Theorem 1.4 (Every symmetric PSD row-stochastic matrix centers to PSD).**

Lean statement: `D5/S3/QuadraticForms/BalancedMarkovGram.center_psd`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/BalancedMarkovGram.center_psd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Uniform projection removes the eigenvalue-one component by an exact PSD congruence.

**Theorem 1.5 (Literal Markov Gram equals uniform plus centered coefficient congruence).**

Lean statement: `D5/S3/QuadraticForms/BalancedMarkovGram.balancedGram_matrix`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/BalancedMarkovGram.balancedGram_matrix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All matrix coordinates agree with the explicit balanced-table expression.

**Theorem 1.6 (Balanced Markov Gram is positive semidefinite).**

Lean statement: `D5/S3/QuadraticForms/BalancedMarkovGram.balancedGram_psd`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/BalancedMarkovGram.balancedGram_psd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual uniform matrix and coefficient pullback both satisfy Mathlib PosSemidef.

**Theorem 1.7 (Balanced lifted Gram has exact unit row sums).**

Lean statement: `D5/S3/QuadraticForms/BalancedMarkovGram.balancedGram_rows`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/BalancedMarkovGram.balancedGram_rows` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every common group coefficient sum vanishes, not just a selected family of rows.

**Theorem 1.8 (Saturated unit inner product forces complete column equality).**

Lean statement: `D5/S3/QuadraticForms/BalancedMarkovGram.unit_columns`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/BalancedMarkovGram.unit_columns` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An actual PSD quadratic zero forces the difference of the two entire matrix columns to vanish.

**Theorem 1.9 (Connected internal observations force all group directions).**

Lean statement: `D5/S3/QuadraticForms/BalancedMarkovGram.connected_columns`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/BalancedMarkovGram.connected_columns` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The finite reflexive-transitive path relation transfers complete column equality to every group vertex.

**Theorem 1.10 (Every balanced PSD stochastic completion has exact Gram reconstruction).**

Lean statement: `D5/S3/QuadraticForms/BalancedMarkovGram.balanced_full_recover`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/BalancedMarkovGram.balanced_full_recover` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Literally observed diagonals and connected internal edge overlaps eliminate every hidden normalized group degree of freedom.

**Theorem 1.11 (Every lifted full Gram has a rational-coordinate inverse).**

Lean statement: `D5/S3/QuadraticForms/BalancedMarkovGram.recover_balancedGram`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/BalancedMarkovGram.recover_balancedGram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact normalized center and one designated group state recover all original entries.

**Theorem 1.12 (All external prescribed port observations are equivalent).**

Lean statement: `D5/S3/QuadraticForms/BalancedMarkovGram.balanced_mask_iff`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/BalancedMarkovGram.balanced_mask_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The nonzero rational weights preserve every original mask equality at arbitrary chosen ports.

**Theorem 1.13 (Literal balanced symmetric PSD row-stochastic completion fiber).**

Lean statement: `D5/S3/QuadraticForms/BalancedMarkovGram.balanced_completion_iff`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/BalancedMarkovGram.balanced_completion_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both directions preserve every source edge equality and reconstruct every full missing entry.

**Theorem 1.14 (Exact eigenvector transfer).**

Lean statement: `D5/S3/QuadraticForms/BalancedMarkovGram.balancedGram_eigen`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/BalancedMarkovGram.balancedGram_eigen` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The centered source eigenvector lifts with scaled eigenvalue and no leakage into the uniform direction.

**Theorem 1.15 (Nonzero group coefficient gives injective spectral map).**

Lean statement: `D5/S3/QuadraticForms/BalancedMarkovGram.table_mulVec_inj`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/BalancedMarkovGram.table_mulVec_inj` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Evaluation at the designated nonzero state recovers every source vector coordinate.

**Theorem 1.16 (Orthogonal complementary directions have zero eigenvalue).**

Lean statement: `D5/S3/QuadraticForms/BalancedMarkovGram.balancedGram_zero_perp`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/BalancedMarkovGram.balancedGram_zero_perp` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Vectors orthogonal to uniform and all table columns are annihilated by the full lifted operator.

**Theorem 1.17 (Actual separated Gram adds exactly one rank).**

Lean statement: `D5/S3/QuadraticForms/BalancedMarkovGram.balanced_rank`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/BalancedMarkovGram.balanced_rank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The explicit augmented coefficient matrix left inverse consumes RationalGramAnchor.separated_rank through PositiveCollisionGram.

**Theorem 1.18 (Exact strictly positive square doubly stochastic factor).**

Lean statement: `D5/S3/QuadraticForms/BalancedMarkovGram.balanced_transition_from_factor`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/BalancedMarkovGram.balanced_transition_from_factor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A Gram factor fits into the remaining square-alphabet coordinates; actual separated-axis and rational Householder theorems give both row and column sums and the precise forward–reverse matrix product.

**Theorem 1.19 (Rational lifted Markov Gram is actual real PSD).**

Lean statement: `D5/S3/QuadraticForms/BalancedMarkovGram.rational_balanced_psd`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/BalancedMarkovGram.rational_balanced_psd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal rational-to-real cast commutes with the entire balanced Gram formula.

**Theorem 1.20 (Actual symmetric centered square root annihilates the all-ones vector).**

Lean statement: `D5/S3/QuadraticForms/BalancedMarkovGram.root_centered_rows`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/BalancedMarkovGram.root_centered_rows` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

No invertibility is required: squared norm of the root acting on ones is zero.

**Theorem 1.21 (Small symmetric PSD root is strictly positive and doubly stochastic).**

Lean statement: `D5/S3/QuadraticForms/BalancedMarkovGram.root_markov_psd`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/BalancedMarkovGram.root_markov_psd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Given the actual PSD root, exact entry bounds and row sums yield a reversible positive Markov transition whose square equals the target.

**Theorem 1.22 (Exact stochastic resetting power identity).**

Lean statement: `D5/S3/QuadraticForms/BalancedMarkovGram.stochastic_power_mix`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/BalancedMarkovGram.stochastic_power_mix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Uniform projection and double stochasticity yield the entire nontrivial power as a geometric scale.

**Theorem 1.23 (Uniform-reset row L1 mixing inequality).**

Lean statement: `D5/S3/QuadraticForms/BalancedMarkovGram.stochastic_power_l1_bound`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/BalancedMarkovGram.stochastic_power_l1_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact power identity and normalized nonnegative row mass bound L1 distance by twice the geometric factor.

## References

- Truth anchor: `D5/S3/QuadraticForms/BalancedMarkovGram.balancedGram_eigen`
- Truth anchor: `D5/S3/QuadraticForms/BalancedMarkovGram.balancedGram_matrix`
- Truth anchor: `D5/S3/QuadraticForms/BalancedMarkovGram.balancedGram_psd`
- Truth anchor: `D5/S3/QuadraticForms/BalancedMarkovGram.balancedGram_rows`
- Truth anchor: `D5/S3/QuadraticForms/BalancedMarkovGram.balancedGram_zero_perp`
- Truth anchor: `D5/S3/QuadraticForms/BalancedMarkovGram.balanced_completion_iff`
- Truth anchor: `D5/S3/QuadraticForms/BalancedMarkovGram.balanced_full_recover`
- Truth anchor: `D5/S3/QuadraticForms/BalancedMarkovGram.balanced_mask_iff`
- Truth anchor: `D5/S3/QuadraticForms/BalancedMarkovGram.balanced_rank`
- Truth anchor: `D5/S3/QuadraticForms/BalancedMarkovGram.balanced_transition_from_factor`
- Truth anchor: `D5/S3/QuadraticForms/BalancedMarkovGram.center_psd`
- Truth anchor: `D5/S3/QuadraticForms/BalancedMarkovGram.connected_columns`
- Truth anchor: `D5/S3/QuadraticForms/BalancedMarkovGram.rational_balanced_psd`
- Truth anchor: `D5/S3/QuadraticForms/BalancedMarkovGram.recover_balancedGram`
- Truth anchor: `D5/S3/QuadraticForms/BalancedMarkovGram.root_centered_rows`
- Truth anchor: `D5/S3/QuadraticForms/BalancedMarkovGram.root_markov_psd`
- Truth anchor: `D5/S3/QuadraticForms/BalancedMarkovGram.stochastic_power_l1_bound`
- Truth anchor: `D5/S3/QuadraticForms/BalancedMarkovGram.stochastic_power_mix`
- Truth anchor: `D5/S3/QuadraticForms/BalancedMarkovGram.table_col_sum`
- Truth anchor: `D5/S3/QuadraticForms/BalancedMarkovGram.table_gram`
- Truth anchor: `D5/S3/QuadraticForms/BalancedMarkovGram.table_mulVec_inj`
- Truth anchor: `D5/S3/QuadraticForms/BalancedMarkovGram.table_transpose_ones`
- Truth anchor: `D5/S3/QuadraticForms/BalancedMarkovGram.unit_columns`
- Dependency: [D5/S3/QuadraticForms/PositiveCollisionGram](PositiveCollisionGram.md)
