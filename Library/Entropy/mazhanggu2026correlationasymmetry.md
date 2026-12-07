---
bibkey: mazhanggu2026correlationasymmetry
authors: Haobo Ma, Wenlin Zhang, and Jie Gu
year: 2026
title: Inferring Entropy Production from Correlation Asymmetry
doi: 10.48550/arXiv.2611.38858
url: https://arxiv.org/abs/2611.38858v1
claim: The initial correlation asymmetry, decay, observed support size and enclosing-disk radius give a sharp nonlinear lower bound on stationary entropy production.
strata_touched: []
license: citation-only
triage: anchor
---

# Entropy production from correlation asymmetry

Equation (8) bounds stationary entropy production from observed correlation slopes and the geometry of the observation values. Appendix B first aggregates stationary fluxes over observation fibers and then allocates dissipation to directed cycles. Equation (22) applies this bound to an oscillatory eigenfunction. Homogeneous rings saturate the spectral bound at unit disk factor. [Observable bound](https://arxiv.org/html/2611.38858v1#S2.E8) · [Spectral bound](https://arxiv.org/html/2611.38858v1#S2.E22)

Section III asks about sharpness below unit disk factor. For fixed support size, disk factor strictly below one, and positive coherence ratio, the infimum over finite chains has a positive gap above equation (22). The argument preserves the eigenfunction equation under flux aggregation and shows that any sequence approaching the bound must have a homogeneous regular-ring limit. The exact improved infimum remains open. [Published question](https://arxiv.org/html/2611.38858v1#S3.p2.1) · [Analytic proof and formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1107)

## Sharp fixed-lag bound for three uniformly stationary states

Section II.4 obtains Eq. (24) by contracting path-space relative entropy to endpoints and applying the short-time bound to the auxiliary generator. Section III asks for a sharp bound at a prescribed nonzero lag. In the uniform three-state model with equilateral readout, the normalized data z = 1 − (Δₐ + Δᵦ)/ρ² + iχₐᵦ/ρ² admit an irreducible, finite-dissipation realization exactly when 0 < |z| < 1 and −log|z| > √3 |Arg z|. The homogeneous ring with smallest absolute compatible phase is a minimizer. Its rate is 4|Arg z| artanh(√3 |Arg z|/(−log|z|))/(√3 τ). For nonzero phase, unresolved winding gives a positive gap over Eq. (24). In particular, negative real z certifies dissipation in this model even when χₐᵦ = 0. The unrestricted optimum, allowing hidden states and nonuniform stationary weights, remains open. [Finite-lag extension](https://arxiv.org/html/2611.38858v1#S2.SS4) · [Proof and Lean request](https://github.com/the-omega-institute/trureturing-requests/issues/1186)

Baake and Sumner classify embeddings for a prescribed transition matrix and identify the negative-axis circulant boundary. Here the data specify the cyclic average of the transition matrix. The harmonic-mean comparison proves that replacing a heterogeneous generator by the least-phase embedding of that average can only decrease the entropy production. Van Vu, Vo and Saito derive finite-time dissipation bounds, Liang and Pigolotti control reversal asymmetry by cycle affinities, and Raux, Maier and Seifert give estimates that use additional increment correlations. The checked sources did not yield the entropy minimization over all generators with the prescribed two correlations. [Baake and Sumner](https://arxiv.org/html/2311.02596v2) · [Van Vu et al.](https://arxiv.org/html/2305.18000v3) · [Liang and Pigolotti](https://doi.org/10.1103/PhysRevE.108.L062101) · [Raux et al.](https://arxiv.org/html/2608.03619v1#S4)

The monitored diagonal quantum jump realization distinguishes the trajectory statistic W from the endpoint residue W modulo three. Its conditional relative entropy measures irreversibility lost on discarding the winding. The AURIC record entropy concerns the distribution of retained outcomes. Wheeler's apparatus-dependent answers locate the choice of observable record. [Environment records](../../Blueprint/D5/S3/Quantum/EnvironmentRecords.md) · [AURIC record law](../Observer/auricfib2026recordshannonrate.md) · [Wheeler](../Observer/wheeler1999informationphysics.md)

## Feasible fixed-lag data with hidden states

For finite irreducible continuous-time chains with the same equilateral readout, the attainable normalized pair of correlations fills the open triangle with vertices 1, exp(2πi/3) and exp(−2πi/3). Long homogeneous rings approximate the two rotation vertices. A stationary reset makes mixtures irreducible and contracts the correlation by an exact scalar, allowing every interior target. A six-state model with oppositely driven hidden modes already exceeds the three-state negative-axis boundary. [Construction and Lean target](https://github.com/the-omega-institute/trureturing-requests/issues/1188)

Writing p₀,p₊,p₋ for the observed increment probabilities and η² = 2(|z|−Re z)/3, the geometric mean of forward and reversed path laws gives τσ ≥ −4 log min{1−η², 1+2 Re z, p₀+2√(p₊p₋)}. The generator for the geometric mean is self-adjoint in the stationary inner product. Its positive semigroup supplies the constraint from negative real correlation, so a negative real z gives positive dissipation even at zero measured asymmetry with arbitrary finite hidden state spaces. The exact unrestricted entropy minimum is still open. [Tilted generator](https://arxiv.org/html/cond-mat/9811220#S2.E15) · [Proof](https://github.com/the-omega-institute/trureturing-requests/issues/1188)
