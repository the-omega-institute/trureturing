# Labelled cap fibres of the literal diamond deficit

## Abstract

The exact labelled cap-mask deficit law for cyclic words in the original sixty-four flags.

The aggregate gluing formula and original local polynomials are due to Wenlin Zhang; see DiamondCapOwnedMarkGluing. Here the cap positions are fixed as a set before summing, so the result gives the exact size of each labelled fibre. Each deficit is six times the word length minus the sum of the literal owned marks.

**Theorem 1.1 (The polynomial of a prescribed cap set factors).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/DiamondCapLabelledDeficit.labelledLossPolynomial_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/DiamondCapLabelledDeficit.labelledLossPolynomial_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix any cap set S with at least two sites. Removing the centre leaves another cap in the exterior. Thus each centre sees the literal cap-containing state, and the verified inventory gives the one-site loss weights: a cap has loss five with multiplicity eighteen; a through state has losses zero, three, four, and five with respective multiplicities eight, sixteen, eight, and fourteen.

The words with this prescribed cap set make one Cartesian product of independent finite site fibres. Multiplying the local polynomials counts the original flags with their exact multiplicities.

**Theorem 1.2 (The pinned exact deficit-ten fibre has an explicit size).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/DiamondCapLabelledDeficit.literalExactPinsCount`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/DiamondCapLabelledDeficit.literalExactPinsCount` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a set R of at least two cap pins and a disjoint exact set A of additional caps. At total deficit five times the size of R plus ten, cancelling the shift due to R leaves coefficient ten of the through polynomial with the additional caps charged five each. The factor eighteen for each cap counts the choices of literal flags.

**Theorem 1.3 (The literal deficit-ten count for every additional cap mask).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/DiamondCapLabelledDeficit.literalPinnedMask_deficitTen`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/DiamondCapLabelledDeficit.literalPinnedMask_deficitTen` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With m at least two unpinned sites, factor out eighteen to the number of pins times eight to the power m minus two. The remaining weights are 196 times the number of site pairs plus 768 times the number of site triples for no additional caps, 252 times m minus one for one additional cap, 324 for two additional caps, and zero for larger masks.

## References

- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/DiamondCapLabelledDeficit.labelledLossPolynomial_eq`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/DiamondCapLabelledDeficit.literalExactPinsCount`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/DiamondCapLabelledDeficit.literalPinnedMask_deficitTen`
- Dependency: [D5/S3/Combinatorics/FacialRandomEmbeddings/DiamondCapOwnedMarkGluing](DiamondCapOwnedMarkGluing.md)
- Dependency: [D5/S3/Combinatorics/FacialRandomEmbeddings/MicrocanonicalCapDependence](MicrocanonicalCapDependence.md)
