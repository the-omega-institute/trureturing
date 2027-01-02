# Literal flag quantum marginal rank

## Abstract

LiteralFlagQuantumMarginal

For full tensor-product basis indexed by actual rank-colored faces, the literal complement partial trace and positivity force the complete-chain support. A first shared-to-differing adjacent rank uniquely completes two distinct flags, isolating the actual coherence entry; finite-face union and intersection discharge this condition. Hence the full complex quantum marginal feasibility constraints at any fixed classical flag diagonal reduce to shared-label zeros. Spectral Gram compression proves the exact rank-bounded equivalence with orthogonal representations of the actual active intersection graph. The paper-level source separately covers convex polyhedral complexes, exact tetrahedral and suspension dimensions, purity ancilla and quantitative stability. Generic Gram/orthogonal-rank correspondence is credited; no arbitrary marginal rank or complexity claim.

**Definition 1.1 (insert coord).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.insertCoord`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.insertCoord` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Insert into the actual full complement tensor basis.

**Theorem 1.2 (insert coord at).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.insert_coord_at`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.insert_coord_at` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The inserted register has exactly its prescribed label.

**Theorem 1.3 (insert coord away).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.insert_coord_away`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.insert_coord_away` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every other register retains its literal complement label.

**Theorem 1.4 (delete insert coord).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.delete_insert_coord`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.delete_insert_coord` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Deleting the inserted register recovers its entire complement tuple.

**Theorem 1.5 (insert delete coord).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.insert_delete_coord`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.insert_delete_coord` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The original tensor index is recovered by deleting and reinserting its coordinate.

**Definition 1.6 (split coord).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.splitCoord`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.splitCoord` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The full actual tensor basis splits equivalently into one coordinate and its complete complement.

**Definition 1.7 (trace coord).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.traceCoord`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.traceCoord` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Actual complement partial trace over the omitted register, including every off-diagonal matrix entry.

**Definition 1.8 (diag weight).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.diagWeight`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.diagWeight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Real diagonal scalar weight of the actual density matrix.

**Theorem 1.9 (trace coord diag).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.trace_coord_diag`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.trace_coord_diag` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual diagonal of a complement quantum marginal equals the protected literal classical marginal.

**Theorem 1.10 (psd diag weight nonneg).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.psd_diag_weight_nonneg`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.psd_diag_weight_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

PSD gives nonnegative classical diagonal weights.

**Theorem 1.11 (psd diag eq real).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.psd_diag_eq_real`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.psd_diag_eq_real` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

PSD diagonal entries are actual real weights.

**Theorem 1.12 (psd column zero).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.psd_column_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.psd_column_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

PSD zero diagonal forces the whole corresponding column to vanish.

**Theorem 1.13 (psd row zero).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.psd_row_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.psd_row_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

PSD zero diagonal forces the whole corresponding row to vanish.

**Definition 1.14 (matrix chain support).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.MatrixChainSupport`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.MatrixChainSupport` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Every matrix entry outside actual chain basis support vanishes.

**Theorem 1.15 (psd zero mask matrix support).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.psd_zero_mask_matrix_support`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.psd_zero_mask_matrix_support` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Zero incompatible full marginal rows force actual PSD matrix support on complete chains.

**Definition 1.16 (shares).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.Shares`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.Shares` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Two actual full cells share a register label.

**Definition 1.17 (local unique).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.LocalUnique`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.LocalUnique` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Rank-adjacent common upper and lower completion uniqueness for physical labels.

**Theorem 1.18 (exists shared boundary).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.exists_shared_boundary`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.exists_shared_boundary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Distinct shared-label chains have a shared rank adjacent to a differing rank.

**Theorem 1.19 (unique shared completion).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.unique_shared_completion`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.unique_shared_completion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The boundary rank is the unique simultaneous completion of the two full complement tuples.

**Theorem 1.20 (trace coord isolates shared).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.trace_coord_isolates_shared`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.trace_coord_isolates_shared` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A literal reduced-matrix entry isolates the corresponding shared-label coherence.

**Theorem 1.21 (offdiag traces iff shared zero).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.offdiag_traces_iff_shared_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.offdiag_traces_iff_shared_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All complete reduced off-diagonals vanish exactly when all actual shared-label coherences vanish.

**Theorem 1.22 (adjacent upper unique).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.adjacent_upper_unique`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.adjacent_upper_unique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Distinct same-rank finite faces identify the common immediate upper face by actual union.

**Theorem 1.23 (adjacent lower unique).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.adjacent_lower_unique`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.adjacent_lower_unique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Distinct same-rank larger faces identify the common immediate lower face by actual intersection.

**Theorem 1.24 (actual face local unique).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.actual_face_local_unique`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.actual_face_local_unique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The protected colored original finite face carrier satisfies local unique completion.

**Theorem 1.25 (actual flag quantum marginal iff).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.actual_flag_quantum_marginal_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.actual_flag_quantum_marginal_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual full quantum margins are exactly classical flag margins plus shared-coherence zeros and forced complete chain support.

**Theorem 1.26 (psd exact rank gram).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.psd_exact_rank_gram`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.psd_exact_rank_gram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A genuine PSD matrix admits an exact Gram factor with row dimension equal to its own rank via its nonzero Hermitian spectrum.

**Definition 1.27 (scale columns).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.scaleColumns`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.scaleColumns` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Scale each actual Gram column by its real weight factor.

**Theorem 1.28 (scaled gram entry).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.scaled_gram_entry`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.scaled_gram_entry` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Scaling Gram columns multiplies each actual product by its two scalar factors.

**Definition 1.29 (flag orthogonal representation).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.FlagOrthogonalRepresentation`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.FlagOrthogonalRepresentation` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Norm-one Gram columns on active flags, with orthogonality exactly required for shared-label graph edges.

**Theorem 1.30 (normalize weighted gram).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.normalize_weighted_gram`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.normalize_weighted_gram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Normalize nonzero weighted Gram columns to produce an active flag orthogonal representation.

**Theorem 1.31 (weighted representation gram).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.weighted_representation_gram`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.weighted_representation_gram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Weight an active orthogonal representation to produce the exact desired density diagonal and shared zeros.

**Theorem 1.32 (actual quantum rank iff).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.actual_quantum_rank_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.actual_quantum_rank_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Given an actual normalized classical flag marginal point, existence of a compatible full PSD quantum state of rank at most R equals existence of an active shared-flag graph orthogonal representation in at most R dimensions.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.FlagOrthogonalRepresentation`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.LocalUnique`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.MatrixChainSupport`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.Shares`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.actual_face_local_unique`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.actual_flag_quantum_marginal_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.actual_quantum_rank_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.adjacent_lower_unique`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.adjacent_upper_unique`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.delete_insert_coord`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.diagWeight`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.exists_shared_boundary`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.insertCoord`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.insert_coord_at`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.insert_coord_away`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.insert_delete_coord`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.normalize_weighted_gram`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.offdiag_traces_iff_shared_zero`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.psd_column_zero`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.psd_diag_eq_real`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.psd_diag_weight_nonneg`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.psd_exact_rank_gram`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.psd_row_zero`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.psd_zero_mask_matrix_support`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.scaleColumns`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.scaled_gram_entry`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.splitCoord`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.traceCoord`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.trace_coord_diag`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.trace_coord_isolates_shared`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.unique_shared_completion`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal.weighted_representation_gram`
- Dependency: [D5/S3/Combinatorics/Probability/Topology/LiteralFacetChainMask](LiteralFacetChainMask.md)
