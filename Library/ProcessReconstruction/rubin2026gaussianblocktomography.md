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
\frac{m^3}{\epsilon^2\min\{k,\sqrt{(1+mc)k},m\}}
\right)
$$
for $0<\epsilon\leq b/\sqrt{1+mc}$ with an absolute $b>0$. The hard
family is number conserving. At $k=m$ and $c=m^{-3/4}$ this yields
$\Omega(m^{19/8}/\epsilon^2)$ in that window. The matching minimax
rate remains open. [Question 10.1](https://arxiv.org/html/2611.13428v3#S10)
· [Proof and formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1876)

For a block of $t$ copies, exterior Schur–Weyl duality decomposes the
passive action into $U(m)$ representations. Dual RSK identifies the
highest-weight distribution with the shape of a Bernoulli matrix. A
bound on its longest occupied chain controls the squared highest
weights, which bound the classical Fisher trace of any block POVM.
The conditional Fisher chain rule preserves the bound under adaptive
block selection. [Highest-weight method](https://arxiv.org/html/2611.07271v2#S3)

At isotropic occupation $pI$, for $1/m\leq p\leq p_0$ with absolute
$p_0>0$, the best block Fisher trace has order
$mpt\min\{t,\sqrt{mpt},m\}$. A covariant measurement of highest-weight
vectors attains the order on both the full and traceless log-fugacity
coordinates. Finite-accuracy attainability remains open.
[Isotropic sharpness proof](https://github.com/the-omega-institute/trureturing-requests/issues/1876)

The hard family postcomposes the cold qudit encoding with a fixed fermionic
mixing channel. The occupation matrix becomes
$cI/2+w(2I+w)^{-1}/2$. Sectorwise Duhamel estimates and exponential
tilting of the isotropic Bernoulli occupations control trace-distance
separation of the resulting states, including pairs with different
eigenbases. The channel acts independently on each copy. Its ancilla
is specified by an occupation probability. A physical work or time
cost would need its own assumptions. [Inverse trace-distance estimate](https://github.com/the-omega-institute/trureturing-requests/issues/1870)

## Cold states with pairing

Let $\nu_j=(1-\lambda_j)/2$ be the canonical occupations, with
$\lambda_j\in[0,1]$ the paired singular values of the Majorana covariance
counted once per mode. On the class $\sum_j\nu_j\leq C$ for fixed $C$, an
adaptive $k$-copy protocol learns the state to trace distance $\epsilon$
from $O_C(m^3/(\epsilon^2\min\{\sqrt{k},m\}))$ copies. The promise
allows arbitrary pairing and an unknown Bogoliubov basis. The
published number-conserving lower bound gives the matching order
for $C\geq 1/2$ in its small-error window. The upper bound also
applies to the promise $\nu_j\leq C/m$ for every mode, with the
matching lower bound on that class for $C\geq 1$.
[Cold paired case and proof](https://github.com/the-omega-institute/trureturing-requests/issues/1874)
· [Published lower bound](https://arxiv.org/html/2611.07271v2#S5)

A constant-accuracy covariance estimate and orthogonal rounding
select a vacuum frame with overlap bounded below in terms of $C$.
In that frame the vacuum-to-two-particle column gives the pairing
two-form, and the one-particle block gives a positive operator after
division by the vacuum probability. The normalized exterior
reconstruction is Lipschitz in the two-form norm and the operator
trace norm, with constants independent of the number of modes.
The first coordinate uses single-copy measurements. The second
uses the accepted one-particle states within each block.
[Weyl covariance estimate](https://arxiv.org/html/2611.13428v3#S6)
· [Bounded-block qudit tomography](https://arxiv.org/html/2609.10514v2)

## Shrinking occupation bands

When all canonical occupations lie in $[p,Cp]$ for fixed $C$ and
$1/m\leq p\leq1/(4C)$, the copy bound for an unknown Bogoliubov basis is
$O_C(m^3/(\epsilon^2\min\{\sqrt{k},1/p\}))$. For instance $p=m^{-3/4}$
and $k=m$ give $O(m^{5/2}/\epsilon^2)$, improving the direct fixed-gap
conversion on this band. The minimax rate for the band remains open.
[Proof and formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1875)

After choosing the reference frame, a phase rotation on one copy
reverses its pairing matrix. Balanced mixing of the two copies
retains the ordinary occupation matrix and cancels the pairing.
The frame estimate makes the resulting state close in trace distance
to the input. Each measurement setting acts on disjoint unions of
mode groups. Their one-particle readout and the bounded-block qudit
Frobenius estimate determine the assigned blocks of the ordinary
occupation matrix. [Qudit second-moment bound](https://arxiv.org/html/2609.10514v2#S2)
