# Identification from Gaussian spectral readouts

## Abstract

Exact Gaussian readouts determine the absolute spectrum at bounded dimension.

**Theorem 1.1 (Finite Gaussian spectral identification).**

Lean statement: `D5/S3/Quantum/Divergence/SpectralReadout/GaussianReadoutIdentification.absMultiplicity_eq_of_hermitian_readouts_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Divergence/SpectralReadout/GaussianReadoutIdentification.absMultiplicity_eq_of_hermitian_readouts_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mingyu Liu and Xian Shi (2026). *Estimating the Quantum Hockey-Stick Divergence on Near-Term Quantum Hardware*. DOI: [10.48550/arXiv.2611.37539](https://doi.org/10.48550/arXiv.2611.37539). URL: <https://arxiv.org/abs/2611.37539v1>.

*Commentary.*

Let the two Hermitian contrast matrices have equal trace and dimension at most d. Equality of their exact Gaussian spectral readings at any 2d distinct positive inverse widths forces equality of every nonzero absolute eigenvalue multiplicity.

The equal trace cancels the linear part of Liu and Shi's equation (5). Oddness of the error function groups positive and negative eigenvalues by magnitude. The remaining difference vanishes at zero. Rolle's theorem gives distinct positive zeros of its derivative, an exponential sum in the squared inverse width. The zero bound for exponential sums then forces all multiplicity differences to vanish.

For two density pairs at the same threshold, the contrast trace is fixed. It and the absolute eigenvalue multiplicities determine the positive-part trace. The theorem uses exact scalar population readings. Estimation from noisy or rounded readings requires a quantitative stability bound.

## References

- Truth anchor: `D5/S3/Quantum/Divergence/SpectralReadout/GaussianReadoutIdentification.absMultiplicity_eq_of_hermitian_readouts_eq`
- Dependency: [D5/S3/Analytic/ExponentialSum/DescartesRule](../../../Analytic/ExponentialSum/DescartesRule.md)
