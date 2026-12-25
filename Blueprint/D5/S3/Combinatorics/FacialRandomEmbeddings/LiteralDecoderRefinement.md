# Exact information refinement and sufficient cap counts

## Abstract

Exact information refinement and sufficient cap counts

**Theorem 1.1 (The conditional minimax envelope obeys a finite Jensen inequality).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDecoderRefinement.envelope_jensen`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDecoderRefinement.envelope_jensen` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact variance identity controls the quadratic branch; combining it with the linear branch gives concavity of the full minimum envelope.

**Theorem 1.2 (Refinement never worsens the attained exact nested-uniform common decoder).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDecoderRefinement.refinement_exact_minimax_le`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDecoderRefinement.refinement_exact_minimax_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both decoders preserve their original observation fibres. Pointwise dual comparison and attained primal-dual equality give the exact data-processing inequality.

**Theorem 1.3 (Same-cardinality cap masks have equal physical and collision-free fibre sizes).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDecoderRefinement.mask_card_invariant`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDecoderRefinement.mask_card_invariant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A permutation of site positions transports the actual original word fibres; the two-cap cyclic gluing formula gives physical total-mark invariance. Both masks must contain the prescribed pins.

**Theorem 1.4 (Exact locations add no minimax advantage over their count).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDecoderRefinement.literal_mask_count_minimax_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDecoderRefinement.literal_mask_count_minimax_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All conditional acceptance rates are constant on masks of the same cardinality, hence every dual pivot and both attained optimal risks agree, including zero-event fibres.

**Theorem 1.5 (Cap count and full cap mask are Blackwell-equivalent observed experiments).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDecoderRefinement.literal_mask_count_blackwell`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDecoderRefinement.literal_mask_count_blackwell` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The same normalized rational stochastic kernel recovers the full mask distribution from the count distribution under both original physical laws. Cardinality is the deterministic reverse kernel. No global word sampler or unrestricted random embedding claim is made.

## References

- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDecoderRefinement.envelope_jensen`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDecoderRefinement.literal_mask_count_blackwell`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDecoderRefinement.literal_mask_count_minimax_eq`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDecoderRefinement.mask_card_invariant`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDecoderRefinement.refinement_exact_minimax_le`
- Dependency: [D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCollisionCountGain](LiteralCollisionCountGain.md)
