---
bibkey: li2026syndromespacing
authors: Xiantao Li
year: 2026
title: "Exploiting non-Markovian information backflow in quantum error mitigation"
doi: 10.48550/arXiv.2611.41678
url: https://arxiv.org/abs/2611.41678v1
claim: "Section VI asks when bath correlations predict a syndrome measurement spacing that lowers final logical error for a fixed code, decoder and storage time."
strata_touched: []
license: citation-only
triage: anchor
---

# Bath observations and syndrome spacing

Li derives the second-order bath response and asks how to choose syndrome spacing. The operational Markov framework distinguishes uninterrupted physical channels from probabilities under interventions. Coherent error correction supplies the syndrome decomposition for a specified rotation and code. [Li, §VI](https://arxiv.org/html/2611.41678v1#S6.p6.1) · [Pollock et al.](https://arxiv.org/abs/1801.09811v1) · [Huang, Doherty and Flammia, §III](https://arxiv.org/abs/1805.08227v2)

Two finite quasi-static baths produce the same uninterrupted physical channel at every time for a three-bit repetition code with two exposed qubits. Both have final-only logical error probability 1/4. With a midpoint syndrome measurement and the same perfect majority recovery each time, one has error 11/32 and the other has error 3/32. Four support points on each side are minimal among distinct finite laws with those uninterrupted data. Finite translation differences preserve the two error values while matching bath moments through any specified finite order. The calculation conditions on the common bath label across all correction rounds. [Exact witness and formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1181)

Uninterrupted tomography gives the bath characteristic function on four lines. For midpoint correction, two probes with interchanged unequal exposure times give the one additional real expectation needed for the error. For every schedule with at least two positive intervals, the final error depends on a mode outside the four lines. The witness specifies a static bath Hamiltonian, scheduled ideal interventions, and final logical error as the comparison metric. [Derivation and scope](https://github.com/the-omega-institute/trureturing-requests/issues/1181)

The opposite schedule rankings also hold with a common independent nonzero rotation rate on the third site. In that case the exact calculation retains the coherent logical amplitude within each syndrome sector. [Three-exposed-site witness](https://github.com/the-omega-institute/trureturing-requests/issues/1181)

## Finite-horizon limits on spectral certification

Li's Theorem 1 gives the inverse-square moment criterion, the uniform overhead bounds, and the limit for continuous spectra. Appendix F.3 gives direct calibration for a specified terminal time. The question here is whether full finite-horizon process data determine the all-duration criterion. [Li, Theorem 1 and Appendix F](https://arxiv.org/html/2611.41678v1#A6)

For the classical real stationary Gaussian subclass with exogenous noise, the complete qubit process on a horizon T is equivalent to the covariance on [−T,T]. Ramsey data recover this covariance by differentiation. Conversely it fixes the entire continuous path law used by any controlled qubit tester on the horizon. For smooth densities bounded by a stretched exponential with exponent a, the threshold for exact identification is a = 1. Below one there are two spectra agreeing on the window and in every polynomial moment. One spectrum has a gap around zero and the other is strictly positive there, so the hidden spectra yield opposite answers to Li's criterion. Above or at the threshold, holomorphy and Fourier uniqueness identify the spectrum. The shifted compact smooth function with stretched-exponential Fourier decay uses the classical Fourier-gap mechanism of Ingham. [Ingham](https://doi.org/10.1112/jlms/s1-9.1.29) · [Analytic proof](../../Blueprint/D5/S3/Quantum/EnvironmentRecords.md#finite-horizon-spectral-certification-for-gaussian-dephasing)

Under a common compact spectral cutoff, one can keep the mass and any finite initial list of even moments fixed and approach a gapped density by densities positive at zero. For m independent runs of duration at most T, transcript total variation is at most mκ² times the integral of the absolute covariance difference over pairs of times in [0,T]². Price's Gaussian derivative identity gives the comparison for adaptive instruments. The moment-matched, band-limited pair gains the factor 2(WT)^(2k+2)/(2k+4)! over the simpler bound mκ²T²‖f−g‖₁. The worst-case decision error is exactly 1/2 for any fixed m even with adaptive system and ancilla instruments. Dynamical decoupling spectroscopy estimates spectra from filter responses. Here the all-duration target and the finite-horizon experimental class are specified explicitly. [Álvarez and Suter](https://arxiv.org/abs/1106.3463) · [Price identity](https://arxiv.org/abs/1710.03576) · [Analytic proof](../../Blueprint/D5/S3/Quantum/EnvironmentRecords.md#finite-horizon-spectral-certification-for-gaussian-dephasing)

The deferred formalization target includes the spectral construction and the adaptive process bound. [Lean request](https://github.com/the-omega-institute/trureturing-requests/issues/1200)

## Thermal-bath response on a finite horizon

In a centered quasifree boson reservoir, Wang and Clerk's quench response with an early constant preparation and a late qubit coherence readout gives a rectangular integral of the imaginary ordered correlation. Ramsey visibility gives the real correlation. One equal-duration family recovers both on a common positive-length interval by a dyadic identity for the integrated response. KMS analyticity and Schwarz reflection then identify the entire coupled spectrum. The classical window ambiguity from the preceding section lifts to same-temperature thermal reservoirs when only Ramsey data are used. Their controlled response distinguishes these reservoirs. At a fixed finite intervention grid, an exact positive moment construction instead gives continuously many nearby temperatures with identical full grid processes and both overhead labels. [Jørgensen and Pollock](https://arxiv.org/html/1902.00315#A3) · [Wang and Clerk](https://arxiv.org/html/2104.02047#A3.E54) · [Paz-Silva, Norris and Viola](https://arxiv.org/abs/1609.01792) · [Analytic proof](../../Blueprint/D5/S3/Quantum/EnvironmentRecords.md#finite-horizon-reconstruction-of-a-thermal-bath-spectrum) · [Finite-grid proof](../../Blueprint/D5/S3/Quantum/EnvironmentRecords.md#exact-ambiguity-on-a-finite-thermal-observation-grid) · [Lean request](https://github.com/the-omega-institute/trureturing-requests/issues/1204)
