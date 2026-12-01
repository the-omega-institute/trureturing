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
