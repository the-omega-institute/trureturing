---
bibkey: khooliwangyang2026observablepropagation
authors: Yuehaw Khoo, Bowen Li, Yuguan Wang, and Siyao Yang
year: 2026
title: Learning observable propagation with sparse local moments
doi: null
url: https://arxiv.org/abs/2611.18448v1
claim: The weighted Walsh condition gives contraction for local Glauber observables. The conclusion leaves the combined Monte Carlo and transfer-tensor truncation analysis for future work.
strata_touched: []
license: citation-only
triage: anchor
---

# Sparse local moments and transfer tensors

Equations (9)–(12) define the retained dynamical maps and causal transfer recursion. Section 5 and Appendix A.1 establish contraction and propagation estimates under condition (31), including the weighted Walsh estimate (47) and its application to each radius-anchored column in (48). Section 7 asks for error analysis combining sampling, low-rank fitting, and memory truncation. [Primary text](https://arxiv.org/html/2611.18448v1#S7)

Preserving the identity column gives a separate quotient for decaying coefficients while allowing nonconstant input to contribute to the constant output. Request #1049 records a uniform-in-time error bound in this setting. Request #1052 records exact hard-cutoff bounds for positive self-adjoint stationary steps and a primitive qubit channel that exhibits cutoff-induced growth. [Glauber theorem](https://github.com/the-omega-institute/trureturing-requests/issues/1049) · [Quantum theorem and witness](https://github.com/the-omega-institute/trureturing-requests/issues/1052)
