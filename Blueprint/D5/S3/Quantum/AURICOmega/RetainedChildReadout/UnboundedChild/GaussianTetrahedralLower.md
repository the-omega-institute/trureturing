# Gaussian-rational lower bound for the tetrahedral reading

## Abstract

Gaussian-rational lower bound for the tetrahedral reading

**Theorem 1.1 (Total variation bounds every subset disagreement).**

Lean statement: `D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/GaussianTetrahedralLower.subset_disagreement`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/GaussianTetrahedralLower.subset_disagreement` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For two finite tables with equal total mass, the differences on any subset sum to the negative of the differences on its complement. The two triangle inequalities bound the absolute subset difference by half the full sum of absolute differences.

**Theorem 1.2 (Total variation lower bound with one child level).**

$$\frac{2}{5 \cdot D^{2}} \le \operatorname{totalVariation}\left(p, \operatorname{densityReading}\left(Y\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/GaussianTetrahedralLower.gaussian_density_error_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The target p is parameterTable at zero. The positive trace-one joint matrix Y has one child level and a positive Gaussian-rational common denominator at most D. Trace one supplies a nonzero diagonal cell. For a different label of the same sign, the target off-diagonal probability is one third of the target diagonal probability. Reduction modulo three and descent exclude that ratio in the Gaussian-rational reading. The difference between three times the off-diagonal reading and the diagonal reading has magnitude at least 1/D². The off-diagonal entry occurs twice by symmetry, so equal masses bound the same difference by five halves times total variation. [Book derivation](https://github.com/the-omega-institute/trureturing/pull/42224)

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/GaussianTetrahedralLower.gaussian_density_error_lower`
- Truth anchor: `D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/GaussianTetrahedralLower.subset_disagreement`
- Dependency: [D5/S3/Quantum/AURICOmega/RetainedChildReadout/RationalReadoutGrid](../RationalReadoutGrid.md)
- Dependency: [D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/RationalDistance](RationalDistance.md)
