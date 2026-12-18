# Labelled cap fibres of the literal diamond deficit

## Abstract

The exact labelled cap-mask deficit law for cyclic words in the original sixty-four flags.

The aggregate gluing formula and original local polynomials are due to Wenlin Zhang; see DiamondCapOwnedMarkGluing. Here the cap positions are fixed as a set before summing, so the result is a labelled input for conditional dependence tests and is not just the aggregate cap-count polynomial. Each deficit is six times the word length minus the sum of the literal owned marks.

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

Fix a set R of at least two cap pins and a disjoint exact set A of additional caps. At total deficit five times the size of R plus ten, cancelling the shift due to R leaves coefficient ten of the through polynomial with the additional caps charged five each. The factor eighteen is retained for every cap because the flags, not just their types, are counted.

This supplies the labelled literal count law used by the abstract deficit-ten dependence model. It does not itself assert those covariance inequalities or a corresponding law on a more general signed graph.

## References

- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/DiamondCapLabelledDeficit.labelledLossPolynomial_eq`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/DiamondCapLabelledDeficit.literalExactPinsCount`
- Dependency: [D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDiamondMarkInventory](LiteralDiamondMarkInventory.md)
