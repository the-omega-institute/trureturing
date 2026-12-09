---
bibkey: rubin2026gaussianblocktomography
authors: Ron Rubin
year: 2026
title: Sample complexity of learning fermionic and bosonic Gaussian states with single-copy and entangled measurements
doi: 10.48550/arXiv.2611.13428
url: https://arxiv.org/html/2611.13428v3
claim: A covariant highest-weight measurement gives an unbiased fermionic covariance estimator and the optimal trace-distance sample order at fixed covariance gap.
strata_touched: []
license: citation-only
triage: anchor
---

# Few-copy fermionic tomography with a covariance gap

The learner may act jointly on at most $k$ fresh copies per round and
retain classical outcomes between rounds. Theorem 6.1 and Proposition
6.2 give the Weyl correction to the highest-weight readout and its exact
first moment. For $m$ modes and a fixed covariance gap $c>0$, the
sample order at trace distance $\epsilon$ is
$\max\{m^3/k,m^2\}/\epsilon^2$, with constants allowed to depend on $c$
and at sufficiently small accuracy. This answers Question 7.2 of the
earlier paper. [Fixed-gap theorem](https://arxiv.org/html/2611.13428v3#S6)
· [Original question](https://arxiv.org/html/2611.07271v2#S7)

Question 10.1 asks for the dependence on $c$ when the gap shrinks with
$m$. A partial lower bound for $0<c\leq 1/2$ and sufficiently large $m$
is
$$
\Omega\!\left(
\frac{m^3}{(1+mc)\min\{\sqrt{k},m\}\epsilon^2}
\right)
$$
for $0<\epsilon\leq b/\sqrt{1+mc}$ with an absolute $b>0$. The hard
family is number conserving. At $k=m$ and $c=m^{-3/4}$ this yields
$\Omega(m^{9/4}/\epsilon^2)$ in that window. The matching minimax
rate remains open. [Question 10.1](https://arxiv.org/html/2611.13428v3#S10)
· [Proof and formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1870)

The proof postcomposes the cold qudit encoding with a fixed fermionic
mixing channel. The occupation matrix becomes
$cI/2+w(2I+w)^{-1}/2$. Sectorwise Duhamel estimates and exponential
tilting of the isotropic Bernoulli occupations control trace-distance
separation of the resulting states, including pairs with different
eigenbases. The channel acts independently on each copy and preserves
the block constraint in the qudit simulation. Its ancilla is specified
by an occupation probability. A physical work or time cost would need
its own assumptions. [Cold encoding and simulation](https://arxiv.org/html/2611.07271v2#S5)
