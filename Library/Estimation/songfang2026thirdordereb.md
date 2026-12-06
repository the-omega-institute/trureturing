---
bibkey: songfang2026thirdordereb
authors: Zhiwei Song and Kun Fang
year: 2026
title: Second-order classical capacity of entanglement-breaking quantum channels
doi: 10.48550/arXiv.2612.05246
url: https://arxiv.org/abs/2612.05246v1
claim: Theorem 1 gives the second-order capacity for entanglement-breaking channels. Proposition 8 constructs a channel with an attainable positive n^(1/3) correction.
strata_touched:
  - D5/S3/Quantum/QuantumChannels/EntanglementAssistedCommunicationValue
license: citation-only
triage: anchor
---

# Third-order classical capacity of a measurement channel

Song and Fang obtain a Gaussian second-order expansion for the
fixed-error classical capacity of every finite-dimensional
entanglement-breaking channel with general encoders. Proposition 8
uses a four-outcome measurement channel with four cyclically related
output distributions. Along the boundary of its channel image, the
entropy excess grows as \(\kappa x^4\) and the information variance
changes as \(b x\), where \(\kappa>0\) and \(b\ne0\). The authors'
product construction gives a positive correction of order \(n^{1/3}\)
for fixed error \(\varepsilon\ne1/2\). [Theorem 1 and Appendix A](https://arxiv.org/html/2612.05246v1)

## Matching upper order with entangled inputs

Every measurement outcome conditioned on preceding outcomes comes
from a one-site marginal of the conditional state. The conditional
information-density increments therefore obey the same variance
bound as a single channel use. If the conditional entropy excess
is \(\ell\), the variance differs from the capacity variance by
\(O(\ell^{1/4})\). A one-sided Gaussian comparison against the
uniform product reference gives an \(O(n^{-1/6})\) error in the
upper tail. Its proof uses a positive rational correction to a
Gaussian distribution function and a weighted Taylor estimate
that retains the conditional mean loss. The likelihood converse
gives a matching \(O(n^{1/3})\) upper correction even for entangled
codewords. This settles the order for the source example at each
fixed \(\varepsilon\ne1/2\). [Proof and formalization targets](https://github.com/the-omega-institute/trureturing-requests/issues/1701)

## Exact coefficient for product and separable encoders

Writing \(z=\Phi^{-1}(\varepsilon)\) and \(B=|zb|/(2\sqrt V)\),
the leading coefficient for product and separable codes is
\(3 B^{4/3}/(4^{4/3}\kappa^{1/3})\) with an \(O(n^{1/6})\)
remainder. Strong concavity of entropy and the variance Hessian
extend the sharp local tradeoff to the full convex channel image.
A uniform Berry–Esseen bound then controls every heterogeneous
product codeword. The source's cyclic code attains the coefficient.
At error \(1/2\), the product and separable expansion is
\(nC+\tfrac12\log n+O(1)\) by its fixed additive subchannel and a
uniform likelihood converse. The unrestricted leading coefficient
remains open. [Finite-blocklength likelihood bounds](https://doi.org/10.1109/TIT.2010.2043769) · [Derivations](https://github.com/the-omega-institute/trureturing-requests/issues/1701)

## A family of third-order capacity scales

For every fixed \(d\ge2\), there is a measurement channel
with input dimension \(4d\) and four classical outputs whose
third-order correction has order \(n^{(d-1)/(2d-1)}\) at
each fixed error other than \(1/2\). The channels all have
\(C=(\log 2)/4\) and \(V=11(\log 2)^2/16\). The upper bound
allows entanglement across channel inputs. The orders \(n^{1/3}\),
\(n^{2/5}\) and \(n^{3/7}\) arise from boundary entropy
deficits of orders four, six and eight, respectively.

For the construction, tune the links and diagonal entries of
a Jacobi matrix so that its ground-eigenvalue curve matches
the Legendre transform of the entropy level through order
\(2d-1\). The truncated lowering operator gives a positive
first unmatched coefficient. The finite-dimensional boundary
is attained by ground states of the matrix pencil, and the
output variance changes linearly along it. A global bound
of \(O(\ell^{1/(2d)})\) for variance drift at entropy deficit
\(\ell\) extends the adaptive converse from the quartic
example to every fixed \(d\). Cyclic product codes attain
the matching order. [Construction and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1701#issuecomment-7455349303)

## Noiseless feedback in the quartic example

A two-block output-feedback code updates its second-block
tilt using the likelihood of the first block. At every fixed
error this strictly improves the \(n^{1/3}\) coefficient
over product and separable codes without feedback. At error
\(1/2\), feedback gives a positive \(n^{1/3}\) correction.
The adaptive converse matches this order. The leading
coefficient for entangled inputs without feedback remains
open. [Feedback proof](https://github.com/the-omega-institute/trureturing-requests/issues/1701#issuecomment-7455159665)
