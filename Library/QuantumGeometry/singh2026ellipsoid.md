---
bibkey: singh2026ellipsoid
authors: Satvik Singh
year: 2026
title: "Gaussian mean width strong converse bound on the classical identification capacity of quantum channels"
doi: null
url: https://arxiv.org/abs/2606.05032
claim: "Section 4.1, equations (4.11)–(4.12), conjectures that the maximally mixed qubit state minimizes the weighted ellipsoid bound for every unital qubit channel."
strata_touched:
  - D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality
license: citation-only
triage: anchor
---

## Verified locator

Source: https://arxiv.org/abs/2606.05032 (arXiv:2606.05032v1, submitted 3 June 2026).

No journal version was identified in the literature screen recorded in preregistration #30661.

## Definitions and conjecture

Section 2.2, equations (2.1)–(2.2), defines for any full-rank density state
$\sigma \in \mathcal{D}_+(B)$ the $\sigma$-weighted inner product
$\langle Y, Z \rangle_\sigma := \operatorname{Tr}(Y \sigma^{-1/2} Z \sigma^{-1/2})$
via the whitening map $\Phi_\sigma(Y) := \sigma^{-1/4} Y \sigma^{-1/4}$ and weight operator
$W_\sigma := \Phi_\sigma^2$.

Section 2.2, equations (2.3)–(2.8), defines the $\sigma$-weighted singular values
$s_a(\mathcal{N}, \sigma)$ of a quantum channel $\mathcal{N}$ as the ordinary Hilbert–Schmidt
singular values of $\Phi_\sigma \circ \mathcal{N}$ in non-increasing order.

Section 4.1, equations (4.11)–(4.12), states the unnumbered conjecture after Proposition 4.2:

> We conjecture that the maximally mixed state is also optimal for the weighted ellipsoid bound in Proposition 4.2, in the sense that
> $$\inf_{\sigma \in \mathcal{D}_+(\mathbb{C}^2)} \inf_{t > 0} \log\left(\sum_{a=0}^3 s_a(\mathcal{N}, \sigma)^t\right) = \inf_{t > 0} \log\left(2^{t/2} \sum_{a=0}^3 s_a^t\right) = \inf_{t > 0} \left[\frac{t}{2} + \log(1 + s_1^t + s_2^t + s_3^t)\right].$$
