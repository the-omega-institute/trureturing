---
bibkey: fanizza2026quantumentropies
authors: Marco Fanizza
year: 2026
title: Quantum entropies violate classical entropy inequalities without entanglement
doi: null
url: https://arxiv.org/abs/2612.06097v1
claim: Fully separable states violate balanced classical entropy inequalities. The conditioned Zhang–Yeung example uses four classical bits and a fifth quantum system. The ordinary four-party case remains open.
strata_touched:
  - D5/S3/Quantum/Information/FourPartyMarginals
  - D5/S3/Quantum/Information/ClassicalADZhangYeung
license: citation-only
triage: anchor
---

# Fanizza, quantum entropies without entanglement

Equation (1.1) gives the ordinary four-party Zhang–Yeung
expression. Theorem 1.1 and Remark 2.2 locate the open
four-party question and distinguish the five-party conditioned
violation. Section 3 constructs the fully separable witness
from six product states on four classical bits and one qubit.
[Fanizza, arXiv:2612.06097v1](https://arxiv.org/html/2612.06097v1)

## Three pure product branches

Write κ_ij for the integral over t ≥ 0 of
p_i p_j/[(p_i+t)(p_j+t)]. For a mixture of three pure product
branches, the ordinary gap is bounded below by 1/2000 times
the sum of the squared overlaps at A, B and C weighted by κ_ij,
provided every such overlap has magnitude at most 39/80.
The statement includes arbitrary complex phases, arbitrary
fourth-party branch kets and zero preparation weights.

The proof integrates the log-determinant expansion of the
weighted marginal Gram matrices. Zero-winding walks give
the length-two lower bound. For s ≥ 1, a change of variables
bounds the s-th moment of each pair factor by κ_ij/(2s−1).
The fourth-party Gram determinant bounds the coefficients
of nonzero-winding walks. Hölder's inequality and a rational
series estimate give the stated radius and margin.
[Proof and exact check](https://github.com/the-omega-institute/trureturing-requests/issues/1431#issuecomment-7460308611)

The anisotropic criterion permits a different strong edge at
each of A, B and C. Within the box of strong magnitudes
[4/5,9/10] and weak magnitudes [0,3/20], the gap is at least
(186061/4180000) times the sum of κ_ij. The unrestricted
ordinary inequality remains open.
[Integrated triangle bound](https://github.com/the-omega-institute/trureturing-requests/issues/1431#issuecomment-7459783859)

## Mixed conditional states at D

Keep Fanizza's labels and pure conditional records at A, B and C.
With three branches and all nine overlap magnitudes at most 5/11,
the gap is at least (163/30250) times the same κ_ij-weighted
squared-overlap sum. The conditional D densities can be singular
or noncommuting, and all pure-site phases are allowed.
[Proof and exact check](https://github.com/the-omega-institute/trureturing-requests/issues/1431#issuecomment-7460646734)

For any finite number of branches, suppose each of the A, B and C
Grams admits phases making every active off-diagonal entry real and
nonpositive. The integrated absolute trace of each D resolvent
product is bounded by the corresponding scalar walk integral. The
pure-site phases then fix the parity of the signs. The length-two
terms yield a quantitative pair bound. Its zero set characterizes
equality for the full gap, using rigidity of the two-factor
comparison. Three equal-weight trine records at each pure site give
a gap of at least 9/16 nats for every choice of the D densities.
[Proof and Lean target](https://github.com/the-omega-institute/trureturing-requests/issues/1431#issuecomment-7461217754)

## Repeated pure-record rays

Imposing nonpositivity only between distinct rays is insufficient
for the quantitative pair bound. Four equal-weight branches with
two copies of each of two rays, overlap −1/2 at the three pure
sites, and a fixed fourth-site density give a gap at most
log(27/16). The proposed pair sum would be 9/16, strictly larger.
The pair zero conditions still suffice for equality without a
phase assumption. They force the active records to split into
mutually orthogonal components, with two pure sites fixed on
each component. When those sites are A and B and the C ray varies,
the conditional D state is constant on the component.
[Counterexample and component argument](https://github.com/the-omega-institute/trureturing-requests/issues/1431#issuecomment-7461806143)
