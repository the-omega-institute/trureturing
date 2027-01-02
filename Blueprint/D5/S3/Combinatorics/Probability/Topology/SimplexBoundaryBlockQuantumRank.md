# Higher simplex boundary full quantum side-register marginal rank

## Abstract

SimplexBoundaryBlockQuantumRank

Actual higher simplex boundary full tensor density matrices with prescribed complete complementary reduced matrices and full side-register blocks have a precise alternating orientation fibre. For a simplex boundary on N vertices, N at least five, the fixed-block exact minimum is C times rank A plus rank B, where C is half of (N-1)!; without fixing the orientation parameter, the exact global minimum is C times the rank of T=A+B. Lower bound uses actual clique and common spectral active normalizers; upper uses the independently checked exact actual orientation colorings and full PSD Gram extension by zero. Trace normalization and entire offdiagonal reduced Q blocks are included. All arbitrary finite complex side registers and singular or noncommuting blocks are permitted. The prior tetrahedron exception has a different exact mixed law; this module does not claim universality for all simplicial complexes.

**Definition 1.1 (simplex target).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.simplexTarget`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.simplexTarget` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The prescribed actual full side-register block on each valid complementary row, zero on invalid rows.

**Theorem 1.2 (flag block sum).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.flag_block_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.flag_block_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual full reduced diagonal matrix block is the sum over all complete permutation-flag completions.

**Theorem 1.3 (block row two sum).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.block_row_two_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.block_row_two_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A valid actual complementary row sums precisely its two adjacent opposite-orientation blocks.

**Theorem 1.4 (simplex block fibre iff).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.simplex_block_fibre_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.simplex_block_fibre_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All actual full complementary side-register reduced matrices match their target iff literal chain support, shared-label entire-block zeros and alternating diagonal matrix assignment hold.

**Theorem 1.5 (simplex block fixed iff).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.simplex_block_fixed_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.simplex_block_fixed_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact literal fixed-block specialization with arbitrary prescribed PSD orientation values A and B.

**Definition 1.6 (flag factor).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.flagFactor`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.flagFactor` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Restriction of an actual complete tensor Gram factor to one full simplex flag and the entire side register.

**Theorem 1.7 (flag factor gram).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.flag_factor_gram`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.flag_factor_gram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The physical complete density block is the corresponding restricted Gram product.

**Theorem 1.8 (simplex fixed rank lower).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.simplex_fixed_rank_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.simplex_fixed_rank_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact arbitrary-row Gram rank lower bound from the full first-vertex clique, using PSD active normalization for both side blocks.

**Definition 1.9 (coordinate frame).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.coordinateFrame`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.coordinateFrame` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Literal coordinate inclusion matrix associated with a finite index map.

**Theorem 1.10 (coordinate gram).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.coordinate_gram`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.coordinate_gram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Gram product between two coordinate frames equals the Kronecker equality indicator of their row slots.

**Theorem 1.11 (coordinate isometry).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.coordinate_isometry`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.coordinate_isometry` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An injective coordinate labeling gives a rectangular isometry.

**Theorem 1.12 (coordinate orthogonal).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.coordinate_orthogonal`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.coordinate_orthogonal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Disjoint coordinate label ranges give zero cross Gram.

**Definition 1.13 (palette rows).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.PaletteRows`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.PaletteRows` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Disjoint finite coordinate palettes of prescribed rank for the two simplex flag signs.

**Definition 1.14 (positive slot).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.positiveSlot`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.positiveSlot` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Embed one positive color range into its coordinate palette.

**Definition 1.15 (negative slot).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.negativeSlot`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.negativeSlot` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Embed one negative color range into its coordinate palette.

**Theorem 1.16 (positive slot injective).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.positive_slot_injective`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.positive_slot_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Positive color slots are distinct.

**Theorem 1.17 (negative slot injective).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.negative_slot_injective`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.negative_slot_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Negative color slots are distinct.

**Definition 1.18 (flag orientation factor).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.flagOrientationFactor`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.flagOrientationFactor` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The actual flag block factor is its sign-dependent coordinate frame times the corresponding side-register PSD Gram factor.

**Theorem 1.19 (orientation factor diag).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.orientation_factor_diag`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.orientation_factor_diag` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The constructed orientation factor diagonal equals exactly the corresponding PSD side block Gram.

**Theorem 1.20 (orientation factor cross).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.orientation_factor_cross`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.orientation_factor_cross` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Distinct flags sharing an actual original face have zero cross Gram, using proper same-sign coloring and disjoint opposite-sign palettes.

**Definition 1.21 (extend flag factor).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.extendFlagFactor`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.extendFlagFactor` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Extend the flag-indexed factor by zero to all invalid complete tensor basis cells.

**Theorem 1.22 (extend flag factor at).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.extend_flag_factor_at`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.extend_flag_factor_at` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The extended factor agrees exactly with the original on every actual full flag.

**Theorem 1.23 (extend flag support).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.extend_flag_support`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.extend_flag_support` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The full Gram matrix of the extended factor is supported only on actual inclusion chains.

**Theorem 1.24 (extend flag gram).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.extend_flag_gram`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.extend_flag_gram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every actual full flag density block is the corresponding exact original factor Gram.

**Theorem 1.25 (simplex fixed rank upper).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.simplex_fixed_rank_upper`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.simplex_fixed_rank_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Build a full PSD tensor matrix attaining the exact half-factorial times the sum of the two prescribed side block ranks.

**Theorem 1.26 (actual simplex block rank iff).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.actual_simplex_block_rank_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.actual_simplex_block_rank_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact actual fixed-side-block PSD existence rank classification for arbitrary higher simplex boundary dimension.

**Theorem 1.27 (simplex trace fixed).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.simplex_trace_fixed`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.simplex_trace_fixed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The full physical matrix trace equals half the total number of flags times the sum of the two side block traces.

**Theorem 1.28 (actual simplex density rank iff).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.actual_simplex_density_rank_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.actual_simplex_density_rank_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact normalized full quantum density fixed-block rank law, with every actual full reduced matrix prescribed.

**Theorem 1.29 (actual simplex global rank iff).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.actual_simplex_global_rank_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.actual_simplex_global_rank_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact global normalized physical rank minimum: half-factorial clique size times prescribed side-support rank, with no fixed orientation block.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.PaletteRows`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.actual_simplex_block_rank_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.actual_simplex_density_rank_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.actual_simplex_global_rank_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.block_row_two_sum`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.coordinateFrame`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.coordinate_gram`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.coordinate_isometry`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.coordinate_orthogonal`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.extendFlagFactor`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.extend_flag_factor_at`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.extend_flag_gram`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.extend_flag_support`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.flagFactor`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.flagOrientationFactor`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.flag_block_sum`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.flag_factor_gram`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.negativeSlot`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.negative_slot_injective`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.orientation_factor_cross`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.orientation_factor_diag`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.positiveSlot`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.positive_slot_injective`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.simplexTarget`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.simplex_block_fibre_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.simplex_block_fixed_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.simplex_fixed_rank_lower`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.simplex_fixed_rank_upper`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank.simplex_trace_fixed`
- Dependency: [D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryFlagCarrier](SimplexBoundaryFlagCarrier.md)
- Dependency: [D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank](TetrahedralBlockQuantumRank.md)
