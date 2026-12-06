# Directed color contractions for marked diamond ribbons

## Abstract

Two directed seam channels contract colored oriented products and detect the literal owned ribbon marks.

**Theorem 1.1 (Detect the literal owned ribbon).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/MarkedDiamondContraction.ribbon_mark_tensor`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/MarkedDiamondContraction.ribbon_mark_tensor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Pin the two mark flags to different binary colors. The resulting contraction vanishes precisely when the two flags are in the same oriented cycle. In the signed chart the outgoing band's mark is on the unrelabelled right flags even when the seam transports labels by a swap.

For a fixed sign word, with O oriented cycles, the unmarked d-color count is d to the power O. When two marked flags are in different cycles their distinct prescribed colors leave O minus 2 free cycles. Independent color replicas can probe several good marks simultaneously without creating spurious color conflicts. The arbitrary-weight coefficient extraction, free rotation gauge reduction and sampler normalization are written follow-ups, not Lean declarations in this draft.

## References

- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/MarkedDiamondContraction.ribbon_mark_tensor`
- Dependency: [D5/S3/Combinatorics/FacialRandomEmbeddings/DirectedFlagColorContraction](DirectedFlagColorContraction.md)
- Dependency: [D5/S3/Combinatorics/FacialRandomEmbeddings/K4SignedRotation](K4SignedRotation.md)
