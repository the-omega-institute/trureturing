# Exact total variation of the rational tables

## Abstract

Exact total variation of the rational tables

**Theorem 1.1 (Exact total variation of the rational tables).**

$$\operatorname{totalVariation}\left(\operatorname{p}\left(k\right), \mathit{pLimit}\right) = \operatorname{delta}\left(k\right) + \operatorname{delta}\left(k\right)^{2}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/RationalDistance.indexed_variation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here p(k) is the real cast of rationalTable k and pLimit is parameterTable 0. Set δ(k) = 1/(4k+2). Break the 64 cells into four diagonal blocks and twelve off-diagonal blocks. The signs of their differences give the formula. [Retained-child derivation](https://github.com/the-omega-institute/trureturing-books/issues/7351#issuecomment-7427339256)

**Theorem 1.2 (Convergence in total variation).**

$$\operatorname{limitAsIndexGrows}\left(\operatorname{totalVariation}\left(\operatorname{p}\left(k\right), \mathit{pLimit}\right)\right) = 0$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/RationalDistance.variation_converges` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The index parameter tends to zero, so the computed distance tends to zero.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/RationalDistance.indexed_variation`
- Truth anchor: `D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/RationalDistance.variation_converges`
