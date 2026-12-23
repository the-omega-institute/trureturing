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

Give the first radiation factor n flavors at every integer charge
and the second n flavors at each of charges zero and one. Every
total-charge space has dimension 2n². The first two environment
covariance moments determine the leading imbalance resolvent
under balanced Gaussian scaling. A cutoff boundary has zero
mean on its empty diagonal label and positive second moment
from the neighboring coherence, so its limiting negative mass
is positive.

For the symmetric three-charge window, write $J_l(e)$ for the
outer shell integral weighted by the l-th power of the brane
variance. The singleton negative mass vanishes at
$4J_2(e)/J_1(e)^2$ in the ratio of the bath scale to n².
The fixed-charge Page count is reached at $2/J_0(e)$.
Cauchy–Schwarz puts the singleton threshold at least twice as
high. The central block vanishes at the larger value with
$J_2(e)+J_2(0)$ in the numerator, and the edge mass persists.
[Finite-width bulk derivation](https://github.com/the-omega-institute/trureturing-requests/issues/1700#issuecomment-7453140183)

## Unequal shell weights and residual negative mass

For positive diagonal first moments \(A_i\) and covariance profile
\(B\), minimize \(p\cdot a-2\sum_i\sqrt{p_i(Bp)_i}\) over the
probability simplex to obtain the leftmost support point of the
vector semicircle law of shift \(a\). A weighted inequality on the
rooted trees realizes a lower bound by positive supersolutions.
The real Cauchy transforms below the support attain this bound,
and convex duality gives the simplex formula. This specializes
Lehner’s edge formula. Bandeira, Boedihardjo and van Handel give
the centered variance-profile form in Lemma 3.2. [Variational formulas](https://arxiv.org/html/2108.06312v2#S3.SS1)

For an interior imbalance in the finite shell model the shift is
\(L A\) and the covariance is \(L B\). The limiting negative mass
vanishes at the bath ratio \(L_*\) given by
$$
\sqrt{L_*}
 =\max_{p\in\Delta_2}\frac{2\sum_i\sqrt{p_i(Bp)_i}}{p\cdot A}.
$$
Positive cross covariance gives a unique optimizer with both
coordinates positive. The threshold strictly exceeds twice the
larger of the two Page count scales. The edge density has a
square-root expansion, and integration gives the \(5/2\) critical
exponent and a prefactor determined by the optimizer.

For a boundary block with one missing diagonal, let \(a\) be the
occupied shift and \(c\) the cross covariance at \(L=1\). The
normalized negative mass is
\(c/(2a A_{\rm sum} L)+(cb-2c^2)/(2a^3 A_{\rm sum} L^2)+O(L^{-3})\),
where \(A_{\rm sum}=\sum_q J_1(q)\) and \(b\) is the occupied
label’s variance at \(L=1\). The separated negative band has an
even analytic trace in \(L^{-1/2}\) after rescaling by \(L\). Schur inertia reduces the
negative eigenvalue count to that of a reflected Wishart matrix at
large \(L\). Both missing diagonals give the exact mass
\(4\sqrt c/(3\pi A_{\rm sum}\sqrt L)\). The local flavor limit
precedes the large-bath limit. [Quadratic vector equations](https://arxiv.org/abs/1506.05095) · [Dyson equation edges](https://arxiv.org/abs/1804.07752)

When a charge shell first opens, the same threshold formula gives
an explicit coefficient. In the two-label block ending at charge
\(Q\), let the upper shell endpoint be \(Q^2+\varepsilon\).
For \(Q\ge2\), fixed width below \(2Q-1\), and tension \(\nu>1/2\),
write \(d=2\sqrt{2}/(3\pi)\), \(y_0=y(0)\), and
\(\eta=J_2^0(Q-1)/(y_0 J_1^0(Q-2))\), with superscript zero
indicating the integrals at \(\varepsilon=0\). Put
\(x=\eta/[1+\sqrt{\eta^2-\eta+1}]\).
The threshold is asymptotic to
\[
\frac{(2-x)^2(1+x)}{(1-x)d\,\varepsilon^{3/2}}.
\]
The opening-shell moments are asymptotic to
\(d\,y_0^\ell\varepsilon^{3/2}\). Rescaling the covariance by
the two shifts reduces the spectral-edge computation to the
profile with diagonal entries \(1,0\) and cross entry \(\eta\).
The coefficient retains the neighboring shell weights. [Derivations and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1700#issuecomment-7454382883)

## Negativity across a charge-shell opening

Put \(\delta=\varepsilon^{3/2}\), \(d=2\sqrt2/(3\pi)\), and
\(x=d\delta L\). Take the equal-flavor limit of the weighted
Gaussian model first. Eliminating the stiff diagonal by a Schur
complement gives the low-band law \(y_0(x+\sqrt{x}s-\eta p)\),
where \(s\) is a standard semicircle and \(p\) is a free square
Marchenko–Pastur variable of mean one. Here \(\eta\) is the
neighboring shell ratio in the threshold formula. Write
\(F_\eta(x)\) for the negative-part trace in units of \(y_0\).
The two endpoint singleton blocks give \(F_0(x)\).
The total negative mass divided by \(\delta\) converges locally
uniformly to \(d y_0(F_\eta(x)+F_0(x))/(x\sum_q J_1^0(q))\).

The singleton contribution vanishes at \(x=4\). The coupled
contribution vanishes at \(x_*=(2-u)^2(1+u)/(1-u)>4\),
where \(u=\eta/(1+\sqrt{\eta^2-\eta+1})\). The negative-part
trace has exponent \(5/2\) there. The fraction of negative
eigenvalues has exponent \(3/2\). In the window
\(x=x_*-w\delta^{2/5}\), the exterior cutoff tail and the
disappearing coupled contribution both have order \(\delta^2\).
Their limiting coefficients add, with the coupled contribution
proportional to \((w_+)^{5/2}\). [Wigner–Wishart cubic](https://arxiv.org/abs/math/0601389) · [Weighted GUE and Wishart](https://doi.org/10.1103/PhysRevE.92.032903) · [Proof and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1700#issuecomment-7454601319)

Cornfeld, Goldstein and Sela established the imbalance decomposition.
Dong, McBride and Weng computed the uncharged PSSY phases.
Hejazi and Shapourian give full-state charge-conserving resolvents
in Appendix D. Relating the weighted Gaussian model to charged
PSSY requires the radiation factorization and the resulting charged
replica moments. [Imbalance decomposition](https://arxiv.org/abs/1804.00632) · [Uncharged PSSY](https://arxiv.org/abs/2110.11947) · [Charge-conserving resolvents](https://arxiv.org/abs/2112.00032)
