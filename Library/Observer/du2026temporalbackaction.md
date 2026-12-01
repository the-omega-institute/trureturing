---
bibkey: du2026temporalbackaction
authors: Yi-Mu Du
year: 2026
title: Overcoming Backaction-Induced Bias in Quantum Temporal Correlations
doi: 10.48550/arXiv.2611.39324
url: https://arxiv.org/abs/2611.39324v1
claim: Independent Gaussian probes with randomized spectral phase control permit universal unbiased estimation of nested temporal commutator and anticommutator correlations at finite strength.
strata_touched: []
license: citation-only
triage: anchor
---

# Controlled temporal correlations and sampling cost

The paper identifies the spectral obstruction for conventional probes and removes it with spectral phase control. Supplement S1 characterizes estimable operator families. Supplement S4 optimizes the variance of locally calibrated factorized estimators. [Du, Theorem 1 and Supplement S4](https://arxiv.org/html/2611.39324v1)

For dimension at least three and symmetric terminal spectrum, the product of local optima also gives the minimax variance over arbitrary joint estimators with the paper's independent controls. The proof uses the span of unitary conjugations on traceless operators and a least favorable product of record laws. A three-slot qubit example achieves a strict gain over full local calibration by using the smaller class of operators carried through the middle cut. [Analytic proofs and formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1117)

For the shifted all-position three-slot qubit family, the odd part of the terminal Gaussian record reduces the exact joint minimax variance at fixed strength to an eight-dimensional Gram matrix. Its extremal certificate uses the convex hull of the physical two-record prefix laws and constructs an attaining estimator. The small-offset expansion at the specified strength includes a penalty for transverse displacement of the worst-case initial Bloch vector. [Exact variance and small-offset proof](https://github.com/the-omega-institute/trureturing-requests/issues/1117#issuecomment-7310056172)
