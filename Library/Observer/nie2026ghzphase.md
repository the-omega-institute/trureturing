---
bibkey: nie2026ghzphase
authors: Junhong Nie; Yaocheng Chen; Yukun Wang; Xiaohan Shan; Yuan Wei; Xingyao Wu
year: 2026
title: "Measurement-Aligned Neural Quantum Tomography: Phase Identifiability and Structured-State Reconstruction"
doi: 10.48550/arXiv.2611.41061
url: https://arxiv.org/abs/2611.41061v1
claim: Equatorial product Pauli settings encode the relative phase of the pure GHZ family in two parity quadratures, which can be extracted from the full measurement record.
strata_touched: []
license: citation-only
triage: anchor
---

# GHZ phase from Pauli measurement records

Section 3.3 derives the pure GHZ outcome likelihood. A setting containing Z is phase blind. With only X and Y, the parity is the sufficient statistic at a fixed setting, and the number of Y sites selects the quadrature and its sign. Section 7.1 estimates the two quadratures directly from recorded data. [Nie et al., §3.3 and §7.1](https://arxiv.org/html/2611.41061v1#S3.SS3)

The corresponding dephased family has unknown visibility in a fixed interval contained in (0,1). For k qubits, the limit of the copy count times the minimax squared phase error is 2(3/2)^k/r₀² for uniform sitewise settings, 2/r₀² for optimized outcome-independent settings, and (2−r₀²)/r₀² for adaptive settings, where r₀ is the lower visibility endpoint. The full-record reduction, lower bounds and a two-stage design attaining the adaptive limit are derived in the formalization request. [Analytic proof and formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1125)
