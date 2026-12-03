---
bibkey: luoxiong2026hadamardconvolution
authors: Laizhen Luo; Chunhe Xiong
year: 2026
title: "Parity-Reflected Complementarity and Quantum-Capacity Regimes of Hadamard-Convolution Channels"
doi: 10.48550/arXiv.2611.40317
url: https://arxiv.org/abs/2611.40317v1
claim: The weak complementary channel of the finite-field Hadamard convolution is the convolution channel with the parity-reflected environment.
strata_touched: []
license: citation-only
triage: anchor
---

# Hadamard convolution and the observer's complementary output

For any number of odd-prime qudits, the coupling sends basis labels (a,b) to ((a+b)/2,(a−b)/2). Theorem 1 identifies the second output with the first output of the parity-reflected environment. Section 6 asks which pure environments admit any completely positive trace-preserving antidegrader. [Luo and Xiong, Theorem 1 and Section 6](https://arxiv.org/html/2611.40317v1#S6)

The paper proof in the formalization request gives a necessary and sufficient condition for both pure and mixed environments. From the weak complementary output, exact simulation holds precisely when the environmental state is invariant under a displaced parity. Weyl twirling reduces the postprocessing to a probability mixture of displacements. For each nonzero Weyl coefficient the two output multipliers have equal modulus, so any displacement with positive weight already implements the required phases. For a pure environment this answers the ordinary antidegradability question. [Proof and formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1153) · [Weyl-covariant representation](https://arxiv.org/abs/quant-ph/0510148) · [Convolution Fourier formula](https://arxiv.org/html/2302.08423v2)

For the full complement of a mixed environment, the necessary and sufficient condition is membership in the convex hull of the pure displaced-parity states. Twirling a symmetric Choi extension yields positive blocks indexed by phase-space displacements. Their sum is the environmental state and each block commutes with its sector's displaced parity. Xiong, Kim, Long and Wu already established sufficiency of the convex-hull condition for this direct channel. Bu and Jaffe established sufficiency for their balanced normalized beam splitters. The proof in the request supplies the converse. Priority for the converse remains provisional because only the publisher abstract of Sun and Jin was available. [Xiong et al., Theorem 3](https://arxiv.org/html/2607.11793v1) · [Bu and Jaffe](https://arxiv.org/html/2401.12105v3) · [Sun and Jin](https://doi.org/10.1103/qnz3-4fsc)

For a qutrit environment with three distinct diagonal weights, the full complement can simulate the main output by reading the purification label together with the second coupling output. These labels determine the input basis label, from which the simulator samples the main output. The weak complement fails the reflection test because every displaced parity exchanges two of the weights. This example isolates a reconstruction benefit from access to the purifying record. [Proof and qutrit example](https://github.com/the-omega-institute/trureturing-requests/issues/1153)

For a reference measurement followed by one Weyl correction per recorded outcome, a family of diagonal environments requires exactly m outcomes. The m computational labels have distinct unordered pair sums, and their weights are proportional to successive powers of two. Each corrected conditional state contributes a singleton or an equal-weight pair of populations. A signed sum on a tree component rules out fewer than m records. Measuring the original basis label attains m. [Record alphabet proof](https://github.com/the-omega-institute/trureturing-requests/issues/1153#issuecomment-7316706922)
