# Saturated correlation paths and exact plane-clone Gram reconstruction

## Abstract

SaturatedCorrelationGram

This module formalizes the actual PSD geometric core of the sparse high-girth correlation completion construction: angular path saturation, complete column locking from two independent anchors, exact cross observations and rank-inflating coefficient congruence. It imports the protected RationalGramAnchor supplier. The separate written graph constructor, rational angle parameter schedule, bipartite coloring, degree and girth proof are not claimed to be native here.

**Theorem 1.1 (Actual PSD Gram Cauchy–Schwarz).**

Lean statement: `D5/S3/QuadraticForms/SaturatedCorrelationGram.pair_cauchy`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/SaturatedCorrelationGram.pair_cauchy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The dot-product quadratic form and its exact zero-kernel equivalence imply Cauchy–Schwarz without a positive-definite assumption.

**Theorem 1.2 (Zero residual locks the full Gram column).**

Lean statement: `D5/S3/QuadraticForms/SaturatedCorrelationGram.column_lock`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/SaturatedCorrelationGram.column_lock` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A unit column with two matching anchor observations and unit projected length equals the prescribed linear combination in every row.

**Theorem 1.3 (Unit PSD correlations lie in the exact interval).**

Lean statement: `D5/S3/QuadraticForms/SaturatedCorrelationGram.correlation_bounds`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/SaturatedCorrelationGram.correlation_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The PSD Cauchy inequality bounds each normalized entry between minus one and one.

**Theorem 1.4 (Angular triangle inequality on actual correlation Gram matrices).**

Lean statement: `D5/S3/QuadraticForms/SaturatedCorrelationGram.angle_triangle`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/SaturatedCorrelationGram.angle_triangle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The proof applies PSD Cauchy to two residual columns and then the exact cosine/arccos identities; no rank or strictness assumption is needed.

**Theorem 1.5 (Arbitrary finite Gram-path angular bound).**

Lean statement: `D5/S3/QuadraticForms/SaturatedCorrelationGram.path_upper`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/SaturatedCorrelationGram.path_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The angular triangle inequality iterates along every finite observed path, including repeated vertices.

**Theorem 1.6 (Saturated path forces both endpoint angles).**

Lean statement: `D5/S3/QuadraticForms/SaturatedCorrelationGram.saturated_path_angles`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/SaturatedCorrelationGram.saturated_path_angles` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Equality of total angular length with the observed endpoint angle fixes both partial distances at every internal index.

**Theorem 1.7 (Saturated path determines every entry of the intermediate column).**

Lean statement: `D5/S3/QuadraticForms/SaturatedCorrelationGram.saturated_path_column`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/SaturatedCorrelationGram.saturated_path_column` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Endpoint correlations combined with zero projected residual give the full two-endpoint column formula.

**Theorem 1.8 (Two observed endpoint columns define an orthonormal Gram plane).**

Lean statement: `D5/S3/QuadraticForms/SaturatedCorrelationGram.axis_orthonormal`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/SaturatedCorrelationGram.axis_orthonormal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The sine-scaled residual is exactly orthogonal to the first endpoint and has unit quadratic norm.

**Theorem 1.9 (Two independent plane anchors force an arbitrary unit leaf).**

Lean statement: `D5/S3/QuadraticForms/SaturatedCorrelationGram.orthonormal_clone_lock`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/SaturatedCorrelationGram.orthonormal_clone_lock` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The determinant of the two angle projections is the sine of their difference; equality of these projections removes all residual components.

**Theorem 1.10 (Literal saturated path and two attachment edges force the complete clone column).**

Lean statement: `D5/S3/QuadraticForms/SaturatedCorrelationGram.saturated_path_clone`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/SaturatedCorrelationGram.saturated_path_clone` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual graph-local hypotheses contain only consecutive path observations, a closing edge, and the two leaf observations. All remaining entries of the clone are forced.

**Theorem 1.11 (An anchor-copy gadget forces equal columns without an equality edge).**

Lean statement: `D5/S3/QuadraticForms/SaturatedCorrelationGram.saturated_path_clone_zero`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/SaturatedCorrelationGram.saturated_path_clone_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The zero-angle leaf is exactly the original anchor, as a consequence of PSD and the saturated path.

**Theorem 1.12 (Cross-clone observation recovers the original axis overlap).**

Lean statement: `D5/S3/QuadraticForms/SaturatedCorrelationGram.common_plane_cross_inverse`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/SaturatedCorrelationGram.common_plane_cross_inverse` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The common orthogonal axis contributions separate exactly; a nonzero sine product recovers any prescribed correlation, including zero.

**Theorem 1.13 (Two separated anchors add exactly two ranks).**

Lean statement: `D5/S3/QuadraticForms/SaturatedCorrelationGram.twoAnchor_rank`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/SaturatedCorrelationGram.twoAnchor_rank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Uses the protected RationalGramAnchor separated rank theorem twice.

**Theorem 1.14 (The actual coefficient congruence has an exact inverse).**

Lean statement: `D5/S3/QuadraticForms/SaturatedCorrelationGram.extendGram_recover`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/SaturatedCorrelationGram.extendGram_recover` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A left inverse of the coefficient matrix recovers the entire augmented Gram, not only its observed entries.

**Theorem 1.15 (Master and terminal rows give the explicit matrix left inverse).**

Lean statement: `D5/S3/QuadraticForms/SaturatedCorrelationGram.terminalLeft_inverse`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/SaturatedCorrelationGram.terminalLeft_inverse` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The terminal formula subtracts the common anchor and divides by the nonzero sine coefficient to recover every original axis.

**Theorem 1.16 (Actual terminal Gram reconstruction preserves PSD and adds exactly two ranks).**

Lean statement: `D5/S3/QuadraticForms/SaturatedCorrelationGram.terminal_extend_iff_rank`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/SaturatedCorrelationGram.terminal_extend_iff_rank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal coefficient matrix and its explicit left inverse yield both directions of PSD and exact matrix rank.

**Theorem 1.17 (All locked columns force the complete coefficient Gram reconstruction).**

Lean statement: `D5/S3/QuadraticForms/SaturatedCorrelationGram.full_locked_gram`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/SaturatedCorrelationGram.full_locked_gram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An actual symmetric PSD Gram with forced column identities and recovered two-axis Gram has no additional unknown entries.

**Theorem 1.18 (The complete locked Gram has the exact recovered rank).**

Lean statement: `D5/S3/QuadraticForms/SaturatedCorrelationGram.full_locked_rank`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/SaturatedCorrelationGram.full_locked_rank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The full reconstruction together with an actual left inverse establishes recovered PSD and rank plus two.

## References

- Truth anchor: `D5/S3/QuadraticForms/SaturatedCorrelationGram.angle_triangle`
- Truth anchor: `D5/S3/QuadraticForms/SaturatedCorrelationGram.axis_orthonormal`
- Truth anchor: `D5/S3/QuadraticForms/SaturatedCorrelationGram.column_lock`
- Truth anchor: `D5/S3/QuadraticForms/SaturatedCorrelationGram.common_plane_cross_inverse`
- Truth anchor: `D5/S3/QuadraticForms/SaturatedCorrelationGram.correlation_bounds`
- Truth anchor: `D5/S3/QuadraticForms/SaturatedCorrelationGram.extendGram_recover`
- Truth anchor: `D5/S3/QuadraticForms/SaturatedCorrelationGram.full_locked_gram`
- Truth anchor: `D5/S3/QuadraticForms/SaturatedCorrelationGram.full_locked_rank`
- Truth anchor: `D5/S3/QuadraticForms/SaturatedCorrelationGram.orthonormal_clone_lock`
- Truth anchor: `D5/S3/QuadraticForms/SaturatedCorrelationGram.pair_cauchy`
- Truth anchor: `D5/S3/QuadraticForms/SaturatedCorrelationGram.path_upper`
- Truth anchor: `D5/S3/QuadraticForms/SaturatedCorrelationGram.saturated_path_angles`
- Truth anchor: `D5/S3/QuadraticForms/SaturatedCorrelationGram.saturated_path_clone`
- Truth anchor: `D5/S3/QuadraticForms/SaturatedCorrelationGram.saturated_path_clone_zero`
- Truth anchor: `D5/S3/QuadraticForms/SaturatedCorrelationGram.saturated_path_column`
- Truth anchor: `D5/S3/QuadraticForms/SaturatedCorrelationGram.terminalLeft_inverse`
- Truth anchor: `D5/S3/QuadraticForms/SaturatedCorrelationGram.terminal_extend_iff_rank`
- Truth anchor: `D5/S3/QuadraticForms/SaturatedCorrelationGram.twoAnchor_rank`
- Dependency: [D5/S3/QuadraticForms/RationalGramAnchor](RationalGramAnchor.md)
