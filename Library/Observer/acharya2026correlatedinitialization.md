---
bibkey: acharya2026correlatedinitialization
authors: Tejas Acharya; Prabha Mandayam; Hui Khoon Ng
year: 2026
title: "Syndrome-adapted quantum error correction for non-Markovian noise"
doi: 10.48550/arXiv.2611.40533
url: https://arxiv.org/abs/2611.40533v1
claim: "Theorem 1 characterizes exact multicycle correction for product initialization. The discussion asks which correlated initializations admit branch-wise correction."
strata_touched: []
license: citation-only
triage: anchor
---

# Bath effects and branch-wise correction

For a scheme satisfying Theorem 1 on every product input in the prescribed code and bath support, the recovered branch has logical identity tensored with a trace-nonincreasing bath operation. The bath effect for the branch is the adjoint of that operation applied to the identity. For a correlated joint initialization, every reachable branch preserves the logical marginal exactly when each of these effects annihilates the difference between the joint state and the product of its marginals under partial trace. This gives the bath observation that distinguishes the correlated example in Appendix B. [Acharya et al., Theorem 1](https://arxiv.org/html/2611.40533v1#Thmtheorem1) · [Discussion](https://arxiv.org/html/2611.40533v1#S5) · [Appendix B](https://arxiv.org/html/2611.40533v1#A2) · [Proof](https://github.com/the-omega-institute/trureturing-requests/issues/1173)

Informationally complete branch effects force product initialization. In a two-dimensional bath, one nonscalar effect already forces every branch-preserved joint state to be separable. The proof reduces the two bath blocks to equal diagonal identities and decomposes the off-diagonal contraction as an average of two unitaries. If all effects are scalar, even a maximally entangled pair can preserve its logical marginal on each branch. For pure states in larger baths, the exact criterion is scalar compression of every effect to the bath Schmidt subspace. This uses known higher-rank numerical-range results and applies them to the syndrome history effects. [Proof and formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1173) · [Choi, Kribs and Życzkowski](https://arxiv.org/abs/math/0511278v2)

For a stationary bath instrument on a d-dimensional bath, histories through round d²−1 suffice to certify all future branch conditions. A stationary two-outcome instrument attains this horizon. Its continue map uses one invertible nonnormal contraction with distinct eigenvalue products. Its other map measures the complementary effect and replaces the bath. The resulting span grows by one dimension per round, and a correlated initialization can first violate preservation at round d²−1. [Sharpness proof](https://github.com/the-omega-institute/trureturing-requests/issues/1173) · [Quantum finite-state machine equivalence](https://arxiv.org/abs/1901.02173)
