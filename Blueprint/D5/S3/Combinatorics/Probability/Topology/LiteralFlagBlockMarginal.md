# Literal full side-register flag marginals

## Abstract

LiteralFlagBlockMarginal

Extend the actual literal flag quantum marginal theorem to a completely arbitrary retained side register. The full complement density matrices impose each diagonal flag block as a matrix-valued marginal sum and isolate every shared-label coherence as a whole operator block. PSD zero incompatibility masks force support on actual finite chains. This works for arbitrary entangled complex matrices and arbitrary side-register dimensions, not only classical traces or block-diagonal global states. The concrete tetrahedral matrix-valued fibre rank classification is a separate application.

**Definition 1.1 (full density).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagBlockMarginal.FullDensity`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/LiteralFlagBlockMarginal.FullDensity` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Full tensor-product density-matrix carrier retaining the entire side register.

**Definition 1.2 (block at).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagBlockMarginal.blockAt`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/LiteralFlagBlockMarginal.blockAt` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Actual side-register matrix block at two full flag indices.

**Definition 1.3 (block slice).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagBlockMarginal.blockSlice`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/LiteralFlagBlockMarginal.blockSlice` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Scalar matrix slice at fixed retained side-register row and column.

**Definition 1.4 (trace block).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagBlockMarginal.traceBlock`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/LiteralFlagBlockMarginal.traceBlock` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Actual complete complement quantum partial trace retaining every side-register matrix entry.

**Definition 1.5 (block marginal).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagBlockMarginal.blockMarginal`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/LiteralFlagBlockMarginal.blockMarginal` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Literal matrix-valued diagonal marginal sum over the omitted flag coordinate.

**Theorem 1.6 (trace block diag entry).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagBlockMarginal.trace_block_diag_entry`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/LiteralFlagBlockMarginal.trace_block_diag_entry` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The full reduced diagonal flag entry equals the matrix-valued marginal block.

**Definition 1.7 (block diagonal).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagBlockMarginal.blockDiagonal`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/LiteralFlagBlockMarginal.blockDiagonal` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Actual block-diagonal full reduced matrix with arbitrary side-register operator blocks.

**Definition 1.8 (block chain support).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagBlockMarginal.BlockChainSupport`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/LiteralFlagBlockMarginal.BlockChainSupport` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Whole side-register blocks outside the physical complete-chain basis vanish.

**Definition 1.9 (block shared zero).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagBlockMarginal.BlockSharedZero`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/LiteralFlagBlockMarginal.BlockSharedZero` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Every distinct shared-label flag pair has zero entire side-register coherence block.

**Theorem 1.10 (block slice psd).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagBlockMarginal.block_slice_psd`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/LiteralFlagBlockMarginal.block_slice_psd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each side-register diagonal-index slice of the full PSD matrix is PSD.

**Theorem 1.11 (block zero mask support).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagBlockMarginal.block_zero_mask_support`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/LiteralFlagBlockMarginal.block_zero_mask_support` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual zero incompatible marginal blocks force full PSD chain support.

**Theorem 1.12 (block support slice).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagBlockMarginal.block_support_slice`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/LiteralFlagBlockMarginal.block_support_slice` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Full block chain support restricts to each scalar retained-index slice.

**Theorem 1.13 (block offdiag trace iff).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagBlockMarginal.block_offdiag_trace_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/LiteralFlagBlockMarginal.block_offdiag_trace_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All complete reduced offdiagonal flag blocks vanish iff all actual shared-label coherence blocks vanish.

**Theorem 1.14 (block marginal iff).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagBlockMarginal.block_marginal_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/LiteralFlagBlockMarginal.block_marginal_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact full block-diagonal quantum marginal feasibility on any complete locally unique chain carrier.

**Theorem 1.15 (actual face block marginal iff).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagBlockMarginal.actual_face_block_marginal_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/LiteralFlagBlockMarginal.actual_face_block_marginal_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual original finite face complexes satisfy the complete side-register block marginal equivalence.

**Theorem 1.16 (block marginal full sum).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagBlockMarginal.block_marginal_full_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/LiteralFlagBlockMarginal.block_marginal_full_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Reindex the actual diagonal block trace as a complete scalar coordinate marginal sum of matrices.

**Theorem 1.17 (block marginal supported sum).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagBlockMarginal.block_marginal_supported_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/LiteralFlagBlockMarginal.block_marginal_supported_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On a supported state restrict the full matrix block sum to the exact literal top-chain incidence carrier.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagBlockMarginal.BlockChainSupport`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagBlockMarginal.BlockSharedZero`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagBlockMarginal.FullDensity`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagBlockMarginal.actual_face_block_marginal_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagBlockMarginal.blockAt`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagBlockMarginal.blockDiagonal`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagBlockMarginal.blockMarginal`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagBlockMarginal.blockSlice`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagBlockMarginal.block_marginal_full_sum`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagBlockMarginal.block_marginal_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagBlockMarginal.block_marginal_supported_sum`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagBlockMarginal.block_offdiag_trace_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagBlockMarginal.block_slice_psd`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagBlockMarginal.block_support_slice`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagBlockMarginal.block_zero_mask_support`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagBlockMarginal.traceBlock`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/LiteralFlagBlockMarginal.trace_block_diag_entry`
- Dependency: [D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal](LiteralFlagQuantumMarginal.md)
