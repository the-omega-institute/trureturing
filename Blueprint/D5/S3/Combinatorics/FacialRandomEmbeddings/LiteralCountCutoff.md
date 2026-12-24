# Exact single-cutoff physical reconstruction

## Abstract

Exact single-cutoff physical reconstruction

**Theorem 1.1 (Exact finite minimax with an explicit shared tie mixture).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCountCutoff.explicit_minimax`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCountCutoff.explicit_minimax` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The weighted breakpoint balances the two losses exactly. All entries strictly above the pivot use one conditional law and those below use the other. A common rational fraction handles ties.

**Theorem 1.2 (Physical-only tail rows have zero conditional distance).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCountCutoff.informative_count_bounds`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCountCutoff.informative_count_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The protected collision-free count ceiling constrains every positive-distance row. The original physical row itself is used as fallback when the collision-free fibre is empty.

**Theorem 1.3 (The original word model has an attained exact one-cutoff minimax decoder).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCountCutoff.literal_one_cutoff_decoder`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCountCutoff.literal_one_cutoff_decoder` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The explicit breakpoint equals the normalized actual count likelihood threshold. On informative counts it strictly decreases, so the mixture is ordered and only one distinct count can require fractional mixing. The row law is normalized, nonnegative, and supported on the actual count fibre. The exact balanced risk equals its dual certificate and beats or ties every competing common count decoder.

**Theorem 1.4 (One-cutoff count decoder beats blind mixing without losing full-mask minimax power).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCountCutoff.literal_cutoff_full_information`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCountCutoff.literal_cutoff_full_information` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The same attained decoder is strictly better than blind half-distance for every allowed excess at least two. The exact full-mask dual value equals the count dual value, so no competing full cap-mask decoder has smaller worst conditional reconstruction risk.

## References

- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCountCutoff.explicit_minimax`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCountCutoff.informative_count_bounds`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCountCutoff.literal_cutoff_full_information`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCountCutoff.literal_one_cutoff_decoder`
- Dependency: [D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCapExcessPolynomial](LiteralCapExcessPolynomial.md)
- Dependency: [D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDecoderRefinement](LiteralDecoderRefinement.md)
