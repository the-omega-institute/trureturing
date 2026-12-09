# Gaussian-rational lower bound for the tetrahedral reading

## Abstract

Gaussian-rational lower bound for the tetrahedral reading

**Theorem 1.1 (Total variation lower bound with one child level).**

$$\frac{1}{96 \cdot D^{2}} \le \operatorname{totalVariation}\left(p, \operatorname{densityReading}\left(Y\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/GaussianTetrahedralLower.gaussian_density_error_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The target p is parameterTable at zero. The positive trace-one joint matrix Y has one child level and a positive Gaussian-rational common denominator at most D. The ratio between two prescribed cells would force a nonzero integer square to equal three times a sum of two integer squares. Reduction modulo three and descent exclude that equality. The target's entries lie on the 1/96 grid. The squared-block denominator bound and the equal total masses then give the total variation estimate. [Book derivation](https://github.com/the-omega-institute/trureturing-books/issues/7351#issuecomment-7428207293)

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/GaussianTetrahedralLower.gaussian_density_error_lower`
- Dependency: [D5/S3/Quantum/AURICOmega/RetainedChildReadout/RationalReadoutGrid](../RationalReadoutGrid.md)
- Dependency: [D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/RationalDistance](RationalDistance.md)
