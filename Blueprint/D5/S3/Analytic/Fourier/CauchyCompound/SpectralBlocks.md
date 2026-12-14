# Finite invariant blocks of the signed continued Cauchy compound

## Abstract

Finite invariant blocks of the signed continued Cauchy compound.

**Theorem 1.1 (Assignment projections are pairwise annihilating).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompound/SpectralBlocks.assignmentProjection_mul`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompound/SpectralBlocks.assignmentProjection_mul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each label assignment applies one scalar projection in every coordinate. If two assignments differ in any slot, their composition has a zero factor there. If they agree in every slot, scalar idempotence recovers the original assignment.

**Theorem 1.2 (The assignments resolve the identity).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompound/SpectralBlocks.sum_assignmentProjection`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompound/SpectralBlocks.sum_assignmentProjection` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Expanding the product of the scalar resolutions of the identity gives the sum over all label assignments on pure products. Density extends the sum to all of product L².

**Theorem 1.3 (Repeated simple labels vanish on signed vectors).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompound/SpectralBlocks.assignmentProjection_eq_zero_of_repeat`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompound/SpectralBlocks.assignmentProjection_eq_zero_of_repeat` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When two slots carry the same simple line, their projected factors are scalar multiples of the same vector. Swapping those slots fixes the assignment image. The swap also commutes with that assignment and negates every signed vector, forcing its image to zero.

**Theorem 1.4 (Grouping by labels and residual count preserves antisymmetry).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompound/SpectralBlocks.blockProjection_mem`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompound/SpectralBlocks.blockProjection_mem` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Coordinate permutations preserve the set of simple labels and the number of residual slots. They reindex the sum over the assignments in a group, so the grouped projection commutes with every permutation and preserves the signed sector.

**Theorem 1.5 (Every surviving group accounts for all slots).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompound/SpectralBlocks.blockProjection_eq_zero_of_size`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompound/SpectralBlocks.blockProjection_eq_zero_of_size` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A surviving assignment uses each selected simple line once. The number of selected lines plus the residual count must therefore be the degree of the compound.

**Theorem 1.6 (Commuting scalar projections give invariant product blocks).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompound/SpectralBlocks.blockProjection_commute`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompound/SpectralBlocks.blockProjection_commute` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A scalar operator commuting with the scalar projections commutes with their coordinate products and hence with each grouped projection. Biorthogonal right eigenvectors and left eigenfunctionals with matching eigenvalues supply such projections. The residual projection is the identity minus their sum, with range the joint kernel of the functionals.

**Theorem 1.7 (The continued Cauchy compound has an invariant chamber decomposition).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompound/SpectralBlocks.continuedCauchyCompoundOp_blocks`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompound/SpectralBlocks.continuedCauchyCompoundOp_blocks` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The signed chamber isometry transports the grouped projections to the actual ordered-chamber compound on the closed parameter interval. These bounded projections sum to the identity and have pairwise zero products. Their closed ranges are invariant because the projections commute with the continued compound operator.

## References

- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompound/SpectralBlocks.assignmentProjection_eq_zero_of_repeat`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompound/SpectralBlocks.assignmentProjection_mul`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompound/SpectralBlocks.blockProjection_commute`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompound/SpectralBlocks.blockProjection_eq_zero_of_size`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompound/SpectralBlocks.blockProjection_mem`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompound/SpectralBlocks.continuedCauchyCompoundOp_blocks`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompound/SpectralBlocks.sum_assignmentProjection`
- Dependency: [D5/S3/Analytic/Fourier/CauchyCompound/ProductAction](ProductAction.md)
