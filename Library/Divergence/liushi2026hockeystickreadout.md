---
bibkey: liushi2026hockeystickreadout
authors: Mingyu Liu and Xian Shi
year: 2026
title: "Estimating the Quantum Hockey-Stick Divergence on Near-Term Quantum Hardware"
doi: 10.48550/arXiv.2611.37539
url: https://arxiv.org/abs/2611.37539v1
claim: "Equation (5) defines a Gaussian-regularized spectral readout. Equation (18) gives its exact gap from the positive-part trace. Corollary 2 gives a one-sided lower bound."
strata_touched:
  - D5/S3/Quantum/Divergence/SpectralReadout/GaussianReadoutIdentification
  - D5/S3/Quantum/Divergence/SpectralReadout/GaussianCollision
license: citation-only
triage: anchor
---

# Exact identification from Gaussian spectral readouts

## Verified locator

- DOI 10.48550/arXiv.2611.37539
- Version 1 https://arxiv.org/abs/2611.37539v1
- [Section II, Eqs. (1) and (5), and Section III, Eq. (18), Theorem 3 and Corollary 2](https://arxiv.org/pdf/2611.37539v1)

## Finite-dimensional identification

At a fixed threshold, the trace of the contrast of two trace-one density
matrices is fixed. After subtracting two Gaussian spectral readings at the
same inverse width, their trace terms cancel. Oddness of the Gaussian primitive
leaves a sum over the distinct positive magnitudes in the combined spectrum,
weighted by the difference of the multiplicities. The derivative is a finite
sum of real exponentials in the squared inverse width.

For two Hermitian matrices of dimension at most $d$ and equal trace, any
$2d$ distinct positive inverse widths determine their nonzero absolute
eigenvalue multiplicities from exact population readings. The positive-part
trace is half the sum of the trace and the sum of the absolute eigenvalues.
The proof uses Rolle's theorem between successive inverse widths, starting
with the automatic zero at width parameter zero, and the existing zero
bound for exponential sums. [Exponential sum zero bound](../../D5/S3/Analytic/ExponentialSum/DescartesRule.lean)

## Unrestricted dimension

For any prescribed finite set of positive Gaussian widths and any threshold
$\gamma\ge1$, there are two commuting density pairs of the same finite
dimension with identical exact readings of Eq. (5) throughout that set.
Their positive-part traces can be arbitrarily close to zero and exactly
one. The construction fixes small positive coordinates where the Gaussian
readout Jacobian is invertible, then adjusts them by an implicit function
while distributing the remaining mass over equal-magnitude entries.
Exponential zero counting proves existence of the invertible Jacobian.
This is a deterministic statement about access to the listed exact
population scalars.

The two-sided spectral gap in Eq. (18) includes the negative eigenvalues
even when only one positive eigenvalue dominates. The paper's Corollary 2
gives a one-sided bound for its stated observation event. The fixed-width
collision concerns the information retained by the combined scalar
readings. [Version 1, Eqs. (5), (18) and (24)](https://arxiv.org/pdf/2611.37539v1)
