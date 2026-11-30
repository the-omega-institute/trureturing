---
bibkey: hayashizhao2026doublemarkov
authors: Masahito Hayashi and Jinpei Zhao
year: 2026
title: "Sufficient Algebras for Conditional Double Markovity"
doi: 10.48550/arXiv.2611.37023
url: https://arxiv.org/abs/2611.37023v1
claim: "Proposition 5 establishes the exact full-rank double Markov implication. Section V raises an approximate counterpart for sufficient algebras and their regional realizations."
strata_touched:
  - D5/S3/Quantum/Divergence/Markov/UmegakiProductSandwich
license: citation-only
triage: anchor
---

# Relative-entropy defects under joint product bounds

## Verified locator

Proposition 5 states the exact implication when the observed marginal is faithful. The last paragraph of Section V asks how sufficient algebras and their realizations change under approximate recovery. [arXiv v1](https://arxiv.org/abs/2611.37023v1) · [DOI](https://doi.org/10.48550/arXiv.2611.37023) · [Section V](https://arxiv.org/html/2611.37023v1#S5.p5.1)

## Quantum partial-trace defects

For faithful finite-dimensional density matrices $P,Q$ on $RBC$, define
$\Delta_E(P,Q)=D(P\Vert Q)-D(\operatorname{Tr}_E P\Vert\operatorname{Tr}_E Q)$
for the subsystem $E$. Suppose both $P$ and $Q$ lie between $mS$ and $MS$ in
positive semidefinite order for a faithful product density $S=s_R\otimes s_B\otimes s_C$
and $0<m\le M$. The finite-dimensional theorem gives
$$
\Delta_{BC}(P,Q)\le \frac{M+m}{2m}\bigl[\Delta_B(P,Q)+\Delta_C(P,Q)\bigr].
$$

The inverse weighted arithmetic form expresses each physical partial-trace
defect as the squared distance to the lifted matrix subspace. At the product
reference, centering both one-factor subspaces at their common lift makes
them orthogonal. Comparing the two quadratic forms on the sum and difference
of the centered directions gives the pointwise coefficient. Integrating
along the affine path from $Q$ to $P$ gives the entropy bound.
[Belzig–Gao–Smith–Wu, §4.1](https://arxiv.org/html/2411.19890v3) ·
[Lin–Sinnamon](https://arxiv.org/abs/1201.6294)

To read this as a conditional mutual information inequality, group the
retained systems as $R=AD$, set $P=\rho_{ABCD}$ and $Q=\rho_A\otimes\rho_{BCD}$,
and use the same subsystem order for both matrices. The three defects are
$I(A:BC\mid D)$, $I(A:B\mid CD)$ and $I(A:C\mid BD)$. A dimension-independent
multiplicative estimate from a sandwich for $\rho_{BCD}$ alone remains open
here. The reference-floor bounds of Gao–Guo–Wang retain erased-dimension
factors. [Gao–Guo–Wang, Lemma E.4](https://arxiv.org/html/2610.28600v1)

The coefficient is optimal analytically when $0<m<1<M$. For the symmetric
bounds $m=1-\epsilon$, $M=1+\epsilon$, let $a,b,c\in\{-1,1\}$ and set
$Q(a,b,c)=(1+rbc)/8$ and $P/Q=1+at(b+c)$, where $0\le r<\epsilon$.
The scalar entropy ratio tends to $1/(1-r)$ as $t$ tends to zero. For general
interior bounds, use the same tilt within a rare reference sector with two
likelihood levels approaching $m$ and $M$, and keep $P=Q$ in the other
sector. The formal theorem establishes the upper bound.
[Bardet–Capel–Rouzé, Theorem 3](https://arxiv.org/abs/2001.07981v3)
