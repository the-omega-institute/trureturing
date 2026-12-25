# Monochrome sector Gram pencil

## Abstract

Monochrome sector Gram pencil

**Theorem 1.1 (Connected monochrome profile line forces repeated sector Gram).**

Lean statement: `D5/S3/Quantum/Tomography/MUB/MonochromeGramPencil.repeated_sector_gram`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Tomography/MUB/MonochromeGramPencil.repeated_sector_gram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For three sectors of four real Bloch axes, use the existing physical Bloch Gram construction. Unit diagonals, the exact mean Gram, the stated incident edge-profile cyclic signed-area and zero-edge matching hypotheses imply equality of two distinct sector Gram matrices. The proof propagates the common line privately from zero-mean cyclic signed areas through nonzero edges and uses an actual kernel vector of the middle three-dimensional Gram with positivity of the two extreme Grams. The packet autocorrelation derivation of these hypotheses and the final quaternion orbit contradiction are separate statements; this theorem does not itself claim an unrestricted MUB exclusion.

## References

- Truth anchor: `D5/S3/Quantum/Tomography/MUB/MonochromeGramPencil.repeated_sector_gram`
- Dependency: [D5/S3/Quantum/FourierCircuit/BipartiteBlochRank](../../FourierCircuit/BipartiteBlochRank.md)
