---
bibkey: dong2026twoqubitcost
authors: Dong-Dong Dong; Xue-Ke Song; Liu Ye; Gerardo Adesso; Dong Wang
year: 2026
title: "Entanglement Cost of an Arbitrary State of Two Qubits"
doi: 10.48550/arXiv.2611.40180
url: https://arxiv.org/abs/2611.40180v1
claim: "The paper proves strong superadditivity of entanglement of formation for a selected two-qubit pair, using a four-block entropy lower bound and a transverse concurrence estimate."
strata_touched: []
license: citation-only
triage: anchor
---

# Two-qubit entanglement cost and the four-block loss

Dong et al. prove strong superadditivity for a selected two-qubit marginal and an arbitrary finite-dimensional bipartite remainder. Their application to product states gives additivity with a two-qubit factor and determines its entanglement cost. The four-block inequality uses the Schatten Hanner inequality for arbitrary complex matrices at every real exponent at least two. Heinävaara's simultaneous joint spectral measure covers the required Hermitian dilations of rectangular matrices. [Dong et al., §S1](https://arxiv.org/html/2611.40180v1#A1) · [Heinävaara, Theorem 1.4](https://arxiv.org/abs/2310.03227)

The deficit of Eq. (S7) is a scalar Jensen gap under the measure reweighted by the squared radius. It vanishes exactly when the parity dilations commute and their squares are proportional to their parity weights. The fourth trace moment gives a dimension-independent lower bound in terms of the commutator and squared-matrix differences. For a specified four-qubit observation that retains the selected pair and all conditional states, varying a relative phase realizes the exact interval of entanglement losses from the Wootters correlation bound up to one bit. [Proof and example](../../Blueprint/D5/S3/Quantum/Entanglement/BellPairLocalGlobalResidual.md#exact-four-block-entanglement-loss-and-stability) · [Lean target #1218](https://github.com/the-omega-institute/trureturing-requests/issues/1218)
