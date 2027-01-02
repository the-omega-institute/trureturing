# Actual tetrahedral full quantum block marginal rank

## Abstract

TetrahedralBlockQuantumRank

For the tetrahedral boundary, complete pair-register reduced density matrices with a fixed valid-row matrix block force all 24 actual flag diagonal blocks into two alternating orientation values. The native normalized rank law is exactly max(4 rank A,4 rank B,3(rank A+rank B)) for any complex PSD A and B with total trace one twelfth. The global optimum is four for side support rank one and three times the side support rank otherwise. This is an actual full matrix-valued partial trace theorem, not an abstract graph surrogate. It depends on LiteralFlagBlockMarginal and TetrahedralMixedFlagRank; no general quantum minimum rank classification is asserted.

**Definition 1.1 (tetra complex).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.tetraComplex`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.tetraComplex` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Actual tetrahedral boundary simplicial complex on four vertices, with all faces of cardinality at most three.

**Definition 1.2 (tx).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.TX`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.TX` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Actual protected dimension-colored faces of the tetrahedral boundary.

**Definition 1.3 (tcell).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.TCell`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.TCell` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Complete tensor basis of three colored face labels.

**Definition 1.4 (tr).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.TR`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.TR` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Actual face-inclusion relation on the tetrahedral boundary.

**Definition 1.5 (tetra set).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.tetraSet`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.tetraSet` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Original vertex, edge, or triangular face of a full flag label.

**Theorem 1.6 (tetra set spec).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.tetra_set_spec`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.tetra_set_spec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Original full flag faces have the correct dimensions and membership.

**Definition 1.7 (flag cell).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.flagCell`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.flagCell` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Maps the 24 full labels to actual three-color tensor cells.

**Theorem 1.8 (every label chain).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.every_label_chain`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.every_label_chain` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every label is an actual inclusion chain.

**Theorem 1.9 (flag cell injective).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.flag_cell_injective`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.flag_cell_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Different labels describe different complete flag cells.

**Theorem 1.10 (full corners covered).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.full_corners_covered`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.full_corners_covered` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All triples of distinct tetrahedral vertices occur in the actual flag labels.

**Theorem 1.11 (chain covered).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.chain_covered`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.chain_covered` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every actual face-inclusion chain uniquely admits a full label, via successive set difference.

**Definition 1.12 (flag equiv).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.flagEquiv`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.flagEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Actual full flags are equivalent to Fin 24.

**Theorem 1.13 (flag conflict actual).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.flag_conflict_actual`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.flag_conflict_actual` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Mixed-rank donor graph is exactly shared-label conflict on the actual carrier.

**Definition 1.14 (mate).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.mate`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.mate` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Literal partner in the given complementary two-rank marginal row.

**Theorem 1.15 (mate sign).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.mate_sign`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.mate_sign` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Partner flag has opposite orientation.

**Theorem 1.16 (mate distinct).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.mate_distinct`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.mate_distinct` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Partner is genuinely different.

**Theorem 1.17 (pair row two flags).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.pair_row_two_flags`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.pair_row_two_flags` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each valid pair row containing a flag consists of exactly that flag and its partner.

**Theorem 1.18 (valid row has flag).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.valid_row_has_flag`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.valid_row_has_flag` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every valid actual complementary pair row admits a full flag completion.

**Definition 1.19 (parent flag).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.parentFlag`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.parentFlag` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Rooted traversal parent on the 24 actual flags.

**Definition 1.20 (level flag).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.levelFlag`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.levelFlag` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Depth of each flag in the finite rooted traversal.

**Definition 1.21 (parent rank).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.parentRank`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.parentRank` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Complementary rank witnessing the parent row.

**Theorem 1.22 (parent traversal).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.parent_traversal`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.parent_traversal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each nonroot flag has a strictly shallower partner along a literal complementary marginal row.

**Theorem 1.23 (matrix fibre propagation).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.matrix_fibre_propagation`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.matrix_fibre_propagation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Matrix row sums fixed to T force alternating constant orientation blocks A and T minus A on the connected actual flag graph.

**Definition 1.24 (uniform target).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.uniformTarget`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.uniformTarget` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Full matrix-valued pair target T on valid rows and zero otherwise.

**Theorem 1.25 (flag block sum).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.flag_block_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.flag_block_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Supported full row trace equals the sum over the actual 24 flags.

**Theorem 1.26 (block row two sum).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.block_row_two_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.block_row_two_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each valid pair row sums exactly its two actual flag diagonal blocks.

**Theorem 1.27 (tetra block fibre iff).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.tetra_block_fibre_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.tetra_block_fibre_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Full actual pair-register reduced matrices equal the target iff support, isolated shared blocks and alternating orientation diagonal blocks hold.

**Theorem 1.28 (tetra block fixed iff).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.tetra_block_fixed_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.tetra_block_fixed_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Specialization fixing two arbitrary orientation blocks A and B.

**Theorem 1.29 (psd active normalizer).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.psd_active_normalizer`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.psd_active_normalizer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A common spectral postcoordinate map normalizes the nonzero support of an arbitrary actual complex PSD matrix.

**Definition 1.30 (block factor).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.blockFactor`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.blockFactor` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Restrict a Gram factor to columns of one actual flag and all side-register labels.

**Theorem 1.31 (actual block gram).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.actual_block_gram`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.actual_block_gram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual full density matrix block is the restricted Gram product.

**Theorem 1.32 (compose gram).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.compose_gram`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.compose_gram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Gram product of composed rectangular factors with a prescribed intermediate overlap.

**Theorem 1.33 (fixed block rank lower).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.fixed_block_rank_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.fixed_block_rank_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Derives all three dimension lower bounds from actual block Gram factors and common active normalizers.

**Theorem 1.34 (split full flag).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.split_full_flag`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.split_full_flag` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every full flag is its corresponding positive or negative label.

**Definition 1.35 (joined factor).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.joinedFactor`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.joinedFactor` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Combines arbitrary PSD Gram factors with the two orientation rectangular isometry families.

**Theorem 1.36 (joined pos).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.joined_pos`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.joined_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Positive orientation joined factor equals its positive isometry times the PSD Gram factor.

**Theorem 1.37 (joined neg).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.joined_neg`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.joined_neg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Negative orientation joined factor equals its negative isometry times the PSD Gram factor.

**Theorem 1.38 (joined diag).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.joined_diag`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.joined_diag` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Joined flag Gram diagonal is the prescribed orientation block.

**Theorem 1.39 (joined cross).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.joined_cross`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.joined_cross` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Joined factors have zero cross Gram whenever two distinct full flags share a simplex label.

**Definition 1.40 (extend block factor).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.extendBlockFactor`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.extendBlockFactor` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Extend the 24 exact block factors by zero to every ambient tensor column.

**Theorem 1.41 (extend block factor at).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.extend_block_factor_at`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.extend_block_factor_at` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Extension agrees with the original factor on each actual full flag.

**Theorem 1.42 (extend block support).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.extend_block_support`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.extend_block_support` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Full extended Gram matrix is supported on actual chains only.

**Theorem 1.43 (extend block gram).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.extend_block_gram`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.extend_block_gram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every supported full density block is the exact joined-factor Gram product.

**Theorem 1.44 (fixed block rank upper).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.fixed_block_rank_upper`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.fixed_block_rank_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Builds an actual full PSD extension attaining the maximum of the three lower bounds.

**Theorem 1.45 (actual block rank iff).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.actual_block_rank_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.actual_block_rank_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact fixed-block existence law over arbitrary finite side-register basis, including zero and singular blocks.

**Theorem 1.46 (trace of fixed blocks).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.trace_of_fixed_blocks`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.trace_of_fixed_blocks` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual full matrix trace equals twelve times the sum of traces of the orientation blocks.

**Theorem 1.47 (actual block density rank iff).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.actual_block_density_rank_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.actual_block_density_rank_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact normalized full quantum density fixed-block rank law.

**Theorem 1.48 (psd rank split).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.psd_rank_split`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.psd_rank_split` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Arbitrary prescribed rank split of a PSD matrix into PSD summands using actual Gram row partitions.

**Theorem 1.49 (psd sum rank le).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.psd_sum_rank_le`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.psd_sum_rank_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Rank subadditivity proved directly through joined Gram factors.

**Theorem 1.50 (actual block global rank iff).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.actual_block_global_rank_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.actual_block_global_rank_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact global minimum full density rank: four at side rank one; three times side rank otherwise.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.TCell`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.TR`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.TX`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.actual_block_density_rank_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.actual_block_global_rank_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.actual_block_gram`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.actual_block_rank_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.blockFactor`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.block_row_two_sum`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.chain_covered`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.compose_gram`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.every_label_chain`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.extendBlockFactor`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.extend_block_factor_at`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.extend_block_gram`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.extend_block_support`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.fixed_block_rank_lower`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.fixed_block_rank_upper`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.flagCell`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.flagEquiv`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.flag_block_sum`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.flag_cell_injective`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.flag_conflict_actual`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.full_corners_covered`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.joinedFactor`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.joined_cross`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.joined_diag`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.joined_neg`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.joined_pos`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.levelFlag`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.mate`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.mate_distinct`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.mate_sign`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.matrix_fibre_propagation`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.pair_row_two_flags`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.parentFlag`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.parentRank`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.parent_traversal`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.psd_active_normalizer`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.psd_rank_split`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.psd_sum_rank_le`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.split_full_flag`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.tetraComplex`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.tetraSet`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.tetra_block_fibre_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.tetra_block_fixed_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.tetra_set_spec`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.trace_of_fixed_blocks`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.uniformTarget`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank.valid_row_has_flag`
- Dependency: [D5/S3/Combinatorics/Probability/Topology/LiteralFlagBlockMarginal](LiteralFlagBlockMarginal.md)
- Dependency: [D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank](TetrahedralMixedFlagRank.md)
