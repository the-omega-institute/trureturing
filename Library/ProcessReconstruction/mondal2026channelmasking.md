---
bibkey: mondal2026channelmasking
authors: Mallika Mondal, Indu Bala, Debanjan Dey Sarkar, Swapan Rana, and Preeti Parashar
year: 2026
title: Masking of quantum channels in arbitrary dimension
doi: 10.48550/arXiv.2612.17255
url: https://arxiv.org/abs/2612.17255v1
claim: Equation (2) defines the common isometric masking of a channel family and Section IV asks about families without the identity channel.
strata_touched:
  - D5/S3/Quantum/EnvironmentRecords
license: citation-only
triage: anchor
---

## Source and scope

Mondal et al. define masking by a common bipartite isometry on channel
outputs, followed by either local partial trace. The two local channels
must each be independent of the family index on every common input.
Section IV asks how this condition generalizes to families without
the identity channel. Bai and Luo already characterize all families
with qubit outputs and give a sufficient population-agreement condition
in higher dimensions. [Mondal et al., Eq. (2) and §IV](https://arxiv.org/html/2612.17255v1) ·
[Bai–Luo, Theorem 1 and Appendix C.3](https://arxiv.org/html/2612.03461v1)

For a fixed basis copier, Cao et al. characterize the masked mixed
states by their common diagonal. Interior slices already realize
dimension $d^2-d$. The equality result below applies to every
bipartite isometric encoder. [Cao et al., Theorem 3.2](https://arxiv.org/html/2004.14572v1#S3.p16.1)

## Maximum hidden dimension and equality

Let $K$ be the real span of all Hermitian output differences between
channels evaluated on the same input. If an isometry masks the family
then $\dim K\le d^2-d$, where $d$ is the common finite output dimension.
Choose a code matrix of maximal rank. Its cross terms against any
other code matrix inject into the joint marginal range, forcing that
range to have dimension at least $d$.

At equality in the bound, the cross terms span the entire joint
marginal range. Using its Hermitian part and rescaling by the maximal
rank code matrix gives a commutative matrix algebra. The primitive
projections of that algebra give an orthonormal basis whose encoded
vectors have pairwise orthogonal supports on each share. Thus when
$\dim K=d^2-d$, maskability is equivalent to equality of the channels'
output populations in some orthonormal basis. The theorem permits
different nonunitary channels and nonunital channels. Every real
traceless Hermitian difference space can already be realized by
two sufficiently small perturbations of a full-rank replacer.
[Proof and Lean targets](https://github.com/the-omega-institute/trureturing-requests/issues/1975)

## Qutrits encoded into two qubits

For two qubit shares, a qutrit-output family is maskable exactly when
$K$ is real symmetric in one orthonormal basis. The two-qubit marginal
kernel is the span of the nine Pauli correlations. Its intersection
with the code operators is given by annihilating the orthogonal output
line. A maximally entangled orthogonal line gives the full five-dimensional
real symmetric traceless space in a suitable qutrit basis. Every other
line gives a two-dimensional logical Pauli plane, which is also real
symmetric in a suitable basis. The explicit real-state encoding gives
sufficiency. [Zhu's construction](https://arxiv.org/html/2010.07843#S5) ·
[Proof and Lean targets](https://github.com/the-omega-institute/trureturing-requests/issues/1975#issuecomment-7614436313)
