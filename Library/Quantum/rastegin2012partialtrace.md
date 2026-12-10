---
bibkey: rastegin2012partialtrace
authors: Alexey E. Rastegin
year: 2012
title: Relations for Certain Symmetric Norms and Anti-norms Before and After Partial Trace
doi: 10.1007/s10955-012-0569-8
url: https://arxiv.org/abs/1202.3853v3
claim: For finite-dimensional operators, partial trace cannot increase a Ky Fan k-sum beyond the input Ky Fan kn-sum, where n is the traced factor's dimension.
strata_touched: []
license: citation-only
triage: anchor
---

# Ky Fan sums under partial trace

## Verified source

Alexey E. Rastegin, Journal of Statistical Physics 148 (2012), 1040-1053;
arXiv:1202.3853v3. Proposition 1 proves the partial-trace inequality for a
family of unitarily invariant norms. Its p=1 specialization is equation (3.8):
the Ky Fan k-sum of the partial trace is at most the Ky Fan kn-sum of the
original operator when the traced factor has dimension n. The author notes
that this specialization had an earlier proof using Ky Fan's maximum principle.

## Use and boundary

In RT Section 36.1, projection onto a flat target factor gives a normalized
diagonal-block sum. Embedding its rectangular coefficient operator in a square
operator and applying the p=1 partial-trace bound yields the Ky Fan step of
equation (36.5). Compression and the d-fold repeated source Schmidt spectrum
are separate steps. The paper does not prove the sector-overlap estimate, the
reference-labelled channel test, or the full product-channel optimum.

For a finite tracial conditional expectation, a rank-k reference projector
lifts through a multiplicity factor of dimension a_j to rank ka_j. The p=1
bound gives the block Ky Fan estimate Σ_(i≤ka_j) λ_i(σ_j). Summing over blocks
and aligning purifications gives the attainable spectrum
g_k=Σ_j Σ_((k−1)a_j<i≤ka_j) λ_i(σ_j), with descending subnormalized spectra and
zero padding. The minimum compatible entropy is H(g). The squared minimax
Hilbert–Schmidt radius is Σ_k g_k²−Tr(σ²) and the minimax forward
relative-entropy loss is S(σ)−H(g). The two estimators both return σ=E(ρ).
[Blueprint](../../Blueprint/D5/S3/Quantum/EnvironmentRecords.md) ·
[Proof and Lean targets](https://github.com/the-omega-institute/trureturing-requests/issues/1790)
