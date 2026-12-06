---
bibkey: digiulio2026chargedpssy
authors: Giuseppe Di Giulio, Thomas Kögel and René Meyer
year: 2026
title: Symmetry-sensitive quantum information measures in a model of charged black hole evaporation
doi: 10.48550/arXiv.2612.04483
url: https://arxiv.org/abs/2612.04483v1
claim: "Equation (92) gives the fixed-total-charge microcanonical Page transition. Section 6 asks how that transition affects radiation–radiation negativity resolved by charge imbalance."
strata_touched:
  - D5/S3/Quantum/Information/AlsingBirrittellaLogNegativitySandwich
license: citation-only
triage: anchor
---

# Charge-resolved Page data and radiation negativity

The one-radiation Page spectrum uses the number of available
microcanonical black-hole states at the chosen charge in Eq. (92).
A two-radiation negativity calculation also specifies the radiation
tensor factors. For additive binary charges, equal outer sector
dimensions $k$ force central sector dimension at least $2k$.
An embedding can place a $k$-dimensional central support in that
larger sector. [Primary question](https://arxiv.org/html/2612.04483v1#S6.p12.1)

## Identical charge spectra and local marginals

For two local charges with even flavor dimension $n$ at each charge,
put $k=n^2$. Fix outer blocks $xI_k,zI_k$ and a central block $yE$,
where $E$ is a rank-$k$ projector. On the central charge sector,
a checkerboard flavor projector paired with its complement has the
same spectrum and both complete local marginals as the coherent
projector onto equal superpositions of the two charge-pair copies. The checkerboard state is
separable. The coherent state's negativity is
$$
\frac{[\sqrt{(x-z)^2+y^2}-x-z]_+}{2(x+y+z)}.
$$
If the upper outer block vanishes, this is the sharp maximum of
zero-imbalance negativity over the observation fiber. A Frobenius
bound on the central coherence and concavity in its squared
singular values give the upper bound. For arbitrary outer blocks
a negative eigenvalue is possible in the zero-imbalance sector
if and only if $ky^2>4xz$. Using the flavor swap as the central
coherence attains the threshold because its partial transpose
has rank one and norm $n$. [Proof and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1700)

## Weighted Gaussian reduction

Use independent complex Wishart blocks with environment counts $m_s$
and weights $w_s$ in total charges $s=0,1,2$. With one flavor per
local charge, partial transpose sends the central coherence to
the zero-imbalance block. Conditioning on one central Gaussian
vector yields a gamma norm times an independent exponential.
Integrating over the two edge variables gives the exact NPT
probability as a beta integral. Equal weights reduce it to
$\Gamma(m_0+m_1)\Gamma(m_1+m_2)/[\Gamma(m_1)\Gamma(m_0+m_1+m_2)]$.
For a missing edge, a populated central sector makes the state
NPT almost surely. At fixed local flavor dimension one the
one-edge cutoff has a vanishing large-environment negativity.
With both local flavor dimensions growing and $m_1/n^2$ tending
to a positive constant, the zero-imbalance block has exactly
$n^2$ negative eigenvalues almost surely and their normalized
mass has a positive lower bound with probability tending to one.
[Exact and asymptotic results](https://github.com/the-omega-institute/trureturing-requests/issues/1700)

## Finite-width bulk thresholds for an equal-flavor charged split
+
Give the first radiation factor n flavors at every integer charge
and the second n flavors at each of charges zero and one. Every
total-charge space has dimension 2n². The first two environment
covariance moments determine the leading imbalance resolvent
under balanced Gaussian scaling. A cutoff boundary has zero
mean on its empty diagonal label and positive second moment
from the neighboring coherence, so its limiting negative mass
is positive.
+
For the symmetric three-charge window, write $J_l(e)$ for the
outer shell integral weighted by the l-th power of the brane
variance. The singleton negative mass vanishes at
$4J_2(e)/J_1(e)^2$ in the ratio of the bath scale to n².
The fixed-charge Page count is reached at $2/J_0(e)$.
Cauchy–Schwarz puts the singleton threshold at least twice as
high. The central block vanishes at the larger value with
$J_2(e)+J_2(0)$ in the numerator, and the edge mass persists.
[Finite-width bulk derivation](https://github.com/the-omega-institute/trureturing-requests/issues/1700#issuecomment-7453140183)
+
Cornfeld, Goldstein and Sela established the imbalance decomposition.
Dong, McBride and Weng computed the uncharged PSSY phases.
Hejazi and Shapourian give full-state charge-conserving resolvents
in Appendix D. Relating the weighted Gaussian model to charged
PSSY requires the radiation factorization and the resulting charged
replica moments. [Imbalance decomposition](https://arxiv.org/abs/1804.00632) · [Uncharged PSSY](https://arxiv.org/abs/2110.11947) · [Charge-conserving resolvents](https://arxiv.org/abs/2112.00032)
