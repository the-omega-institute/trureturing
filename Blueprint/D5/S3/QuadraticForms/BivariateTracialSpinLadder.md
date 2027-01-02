# Real matrix spin ladder and highest-weight dimension bound

## Abstract

BivariateTracialSpinLadder

Native exact real symmetric matrix ladder identities, finite chain termination, highest-weight quantization, and spectral dimension bound for the two cubic relations. The full orthogonal spin decomposition and sextic tracial moment representability criterion remain in the written proof.

**Definition 1.1 (bracket).**

Lean statement: `D5/S3/QuadraticForms/BivariateTracialSpinLadder.bracket`

*Formalization.* `D5/S3/QuadraticForms/BivariateTracialSpinLadder.bracket` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Actual real matrix commutator.

**Definition 1.2 (raising).**

Lean statement: `D5/S3/QuadraticForms/BivariateTracialSpinLadder.raising`

*Formalization.* `D5/S3/QuadraticForms/BivariateTracialSpinLadder.raising` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Real raising matrix from the two symmetric letters.

**Theorem 1.3 (raising transpose).**

Lean statement: `D5/S3/QuadraticForms/BivariateTracialSpinLadder.raising_transpose`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/BivariateTracialSpinLadder.raising_transpose` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Its transpose is the real lowering matrix.

**Theorem 1.4 (bracket raising).**

Lean statement: `D5/S3/QuadraticForms/BivariateTracialSpinLadder.bracket_raising`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/BivariateTracialSpinLadder.bracket_raising` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

First forced cubic relation gives the raising commutator.

**Theorem 1.5 (bracket lowering).**

Lean statement: `D5/S3/QuadraticForms/BivariateTracialSpinLadder.bracket_lowering`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/BivariateTracialSpinLadder.bracket_lowering` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

First cubic relation gives the lowering commutator.

**Theorem 1.6 (bracket raising lowering).**

Lean statement: `D5/S3/QuadraticForms/BivariateTracialSpinLadder.bracket_raising_lowering`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/BivariateTracialSpinLadder.bracket_raising_lowering` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Second cubic relation gives the exact two-times-A commutator.

**Definition 1.7 (chain).**

Lean statement: `D5/S3/QuadraticForms/BivariateTracialSpinLadder.chain`

*Formalization.* `D5/S3/QuadraticForms/BivariateTracialSpinLadder.chain` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Actual successive transpose-matrix applications to a vector.

**Theorem 1.8 (chain zero).**

Lean statement: `D5/S3/QuadraticForms/BivariateTracialSpinLadder.chain_zero`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/BivariateTracialSpinLadder.chain_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Zeroth chain vector.

**Theorem 1.9 (chain succ).**

Lean statement: `D5/S3/QuadraticForms/BivariateTracialSpinLadder.chain_succ`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/BivariateTracialSpinLadder.chain_succ` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Successive lowering step.

**Theorem 1.10 (chain eigen).**

Lean statement: `D5/S3/QuadraticForms/BivariateTracialSpinLadder.chain_eigen`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/BivariateTracialSpinLadder.chain_eigen` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every lowering step shifts the eigenvalue by minus one.

**Theorem 1.11 (chain raise).**

Lean statement: `D5/S3/QuadraticForms/BivariateTracialSpinLadder.chain_raise`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/BivariateTracialSpinLadder.chain_raise` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact coefficient when raising the lowered highest-weight chain.

**Theorem 1.12 (chain norm sq).**

Lean statement: `D5/S3/QuadraticForms/BivariateTracialSpinLadder.chain_norm_sq`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/BivariateTracialSpinLadder.chain_norm_sq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact Euclidean squared-norm recurrence on the chain.

**Theorem 1.13 (chain zero by dimension).**

Lean statement: `D5/S3/QuadraticForms/BivariateTracialSpinLadder.chain_zero_by_dimension`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/BivariateTracialSpinLadder.chain_zero_by_dimension` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Distinct eigenvectors force zero by the actual finite matrix dimension.

**Theorem 1.14 (highest weight).**

Lean statement: `D5/S3/QuadraticForms/BivariateTracialSpinLadder.highest_weight`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/BivariateTracialSpinLadder.highest_weight` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A nonzero highest-weight vector forces a positive integer chain length at most matrix dimension and weight half of length minus one.

**Theorem 1.15 (raises to top).**

Lean statement: `D5/S3/QuadraticForms/BivariateTracialSpinLadder.raises_to_top`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/BivariateTracialSpinLadder.raises_to_top` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

There exists a nonzero highest-weight vector with eigenvalue increased by a nonnegative integer, constructed by raising.

**Theorem 1.16 (eigenvalue upper).**

Lean statement: `D5/S3/QuadraticForms/BivariateTracialSpinLadder.eigenvalue_upper`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/BivariateTracialSpinLadder.eigenvalue_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every eigenvalue satisfies the actual dimension upper bound.

**Theorem 1.17 (eigenvalue abs bound).**

Lean statement: `D5/S3/QuadraticForms/BivariateTracialSpinLadder.eigenvalue_abs_bound`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/BivariateTracialSpinLadder.eigenvalue_abs_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both spectral endpoints satisfy the actual real spin dimension inequality.

**Theorem 1.18 (cubic spin highest weight).**

Lean statement: `D5/S3/QuadraticForms/BivariateTracialSpinLadder.cubic_spin_highest_weight`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/BivariateTracialSpinLadder.cubic_spin_highest_weight` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Direct transfer from the two cubic matrix relations to the highest-weight conclusion.

## References

- Truth anchor: `D5/S3/QuadraticForms/BivariateTracialSpinLadder.bracket`
- Truth anchor: `D5/S3/QuadraticForms/BivariateTracialSpinLadder.bracket_lowering`
- Truth anchor: `D5/S3/QuadraticForms/BivariateTracialSpinLadder.bracket_raising`
- Truth anchor: `D5/S3/QuadraticForms/BivariateTracialSpinLadder.bracket_raising_lowering`
- Truth anchor: `D5/S3/QuadraticForms/BivariateTracialSpinLadder.chain`
- Truth anchor: `D5/S3/QuadraticForms/BivariateTracialSpinLadder.chain_eigen`
- Truth anchor: `D5/S3/QuadraticForms/BivariateTracialSpinLadder.chain_norm_sq`
- Truth anchor: `D5/S3/QuadraticForms/BivariateTracialSpinLadder.chain_raise`
- Truth anchor: `D5/S3/QuadraticForms/BivariateTracialSpinLadder.chain_succ`
- Truth anchor: `D5/S3/QuadraticForms/BivariateTracialSpinLadder.chain_zero`
- Truth anchor: `D5/S3/QuadraticForms/BivariateTracialSpinLadder.chain_zero_by_dimension`
- Truth anchor: `D5/S3/QuadraticForms/BivariateTracialSpinLadder.cubic_spin_highest_weight`
- Truth anchor: `D5/S3/QuadraticForms/BivariateTracialSpinLadder.eigenvalue_abs_bound`
- Truth anchor: `D5/S3/QuadraticForms/BivariateTracialSpinLadder.eigenvalue_upper`
- Truth anchor: `D5/S3/QuadraticForms/BivariateTracialSpinLadder.highest_weight`
- Truth anchor: `D5/S3/QuadraticForms/BivariateTracialSpinLadder.raises_to_top`
- Truth anchor: `D5/S3/QuadraticForms/BivariateTracialSpinLadder.raising`
- Truth anchor: `D5/S3/QuadraticForms/BivariateTracialSpinLadder.raising_transpose`
