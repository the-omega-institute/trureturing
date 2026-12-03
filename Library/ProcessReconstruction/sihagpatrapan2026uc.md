---
bibkey: sihagpatrapan2026uc
authors: Saurabh Sihag; Partha Patra; A. K. Pan
year: 2026
title: "Full characterization of classicality in minimal no-input causal network: A noise-robust witness"
doi: null
url: https://arxiv.org/abs/2612.00261v1
claim: Section IX asks whether a separable measurement by the central party reveals nonclassicality.
strata_touched:
  - D5/S3/Quantum/EnvironmentRecords
license: citation-only
triage: anchor
---

# Binary records in the Unrelated Confounders network

Two independent sources reach Bob, and his one-bit outcome selects the
measurements at Alice and Charlie. The paper gives the classical
criterion and identifies the open case of a separable Bob measurement
in Section IX. Both effects are required to be separable.
[Source](https://arxiv.org/html/2612.00261v1#S9.p2)

The exact behavior set for finite-dimensional separable measurements
reduces to independently flagged pairs of two-qubit sources, with at
most eight flags on each side. After common projective dilations and
purification at Bob, the two endpoint projections split into
one- and two-dimensional blocks. Compress to each pair of Schmidt
supports, then apply affine sparsification to the two flag laws in
turn. The compressed two-qubit PPT effects are separable. The converse
uses the same independent flags as physical source registers. The
result is a finite polynomial feasibility problem for the source
question. [Proof and formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1303)

If Bob's measurement has a one-way implementation with at most two
first-leg outcomes, the second leg has a common classical response
coupling. The coupling matches the two conditional laws and excludes
pairs assigning opposite outputs to the same Charlie setting. The
unconditional Charlie marginals give the singleton weighted Hall
bounds. This is the binary-input Instrumental mechanism. Three first outcomes suffice. The construction uses a classical
qutrit flag on one source and an independent Bell pair on the other.
Both of Bob’s binary effects are separable projections. Equation (7)
evaluated on the eight observed probabilities is exactly −5/23232,
which violates the bound for every classical UC distribution.
[Van Himbeeck et al.](https://arxiv.org/html/1804.04119)

[Exact counterexample](https://github.com/the-omega-institute/trureturing-requests/issues/1303#issuecomment-7362467335) · [Direct classical exclusion](https://github.com/the-omega-institute/trureturing-requests/issues/1303#issuecomment-7362484347) · [Source witness](https://arxiv.org/html/2612.00261v1#S4.E7)

Two independently emitted pure qubit pairs suffice using a three-outcome
first measurement and nonprojective separable global effects. Exact
Born traces and the response-pair rectangle exclude all classical
realizations. One-dimensional Bob legs always allow a classical
simulation, so the Bob dimensions (2,2) are minimal.
[Minimal-dimension certificate](https://github.com/the-omega-institute/trureturing-requests/issues/1303#issuecomment-7363021202)
