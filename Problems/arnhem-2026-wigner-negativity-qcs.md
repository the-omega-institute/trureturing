---
slug: arnhem-2026-wigner-negativity-qcs
bibkey: arnhem2026wignerqcs
doi: 10.48550/arXiv.2610.10073
url: https://arxiv.org/abs/2610.10073v1
triage: theorem
motivation_gids:
  - D5/S3/Quantum/Analysis/Wigner/ExactSmallQCS.squaredQuadratureValues_infimum
  - D5/S3/Quantum/Analysis/Wigner/MixedQCSRatio.exact_wigner_mass_weak_commutator_bound
---

# Fixed Wigner negativity and vanishing quadrature coherence scale

## Problem

Matthieu Arnhem, Valerio Crescimanna, Giuseppe Patera, and Stephan De Bièvre,
*Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*,
arXiv:2610.10073v1 [quant-ph], 7 October 2026,
DOI 10.48550/arXiv.2610.10073. Section XI, p. 23 states

> More generally, we formulate the following conjecture. Let

$$
\mathcal C(N)=\min_{\rho,\,\mathcal N(\rho)=N}\mathcal C(\rho)\tag{130}
$$

> this is the smallest quadrature coherence scale (and hence the largest coherence time) of any state with a fixed Wigner negativity N. Then

$$
\lim_{N\to+\infty}\mathcal C(N)=+\infty.\tag{131}
$$

> More precisely, one may expect that, as for the Fock states and the optimal cubic Gaussian states

$$
\mathcal C(N)\sim N,\tag{132}
$$

> for large N.

The preregistered quantified settlement is [#35798](https://github.com/the-omega-institute/trureturing/issues/35798).
The pinned text is at [Section XI, printed p. 23](https://arxiv.org/pdf/2610.10073v1#page=23).
The scope is one mode over all states with the prescribed absolute mass and
finite QCS, including mixed states.

## Motivation

By Eqs. (4)–(6), $\alpha=(q+ip)/\sqrt2$ and $d^2\alpha=dq\,dp/2$.
Write $w=W/2$ so $\int w\,dq\,dp=1$. Equation (33) is
$\mathcal N(\rho)=\int|w|\,dq\,dp$, with baseline one. In the position representation
$H=L^2(\mathbb R,\mathbb C)$ the transform of the position kernel is

$$
w(q,p)=\frac{1}{2\pi}\int_{\mathbb R}e^{ipu}K(q-u/2,q+u/2)\,du.
$$

Equation (40) is the ratio

$$
\mathcal C(\rho)^2=\frac{\operatorname{Tr}(Q^*Q)+\operatorname{Tr}(P^*P)}
{2\operatorname{Tr}(\rho^2)},
$$

where $Q=[\hat q,\rho]$ and $P=[\hat p,\rho]$ mean bounded Hilbert–Schmidt
extensions of the weak commutator forms. On $D(\hat q)=\{f\in H:xf\in H\}$,
$\hat q f=xf$. With the Fourier convention $\mathcal F f(\xi)=\int e^{-2\pi i x\xi}f(x)\,dx$,
$D(\hat p)=\{f\in H:\xi\mathcal F f\in H\}$ and
$\hat p f=2\pi\mathcal F^{-1}(\xi\mathcal F f)$.
The pairings are $\langle f,Qg\rangle=\langle\hat q f,\rho g\rangle-\langle f,\rho\hat q g\rangle$
and the same equation for momentum with both arguments ranging over its full first domain.
For a self-adjoint state these are the commutator adjoint-product traces in (40).

## Gap

The literature search in #35798 covered the exact title, QCS and fixed-negativity
terminology, citation indexes, and the repository. No preexisting settlement of
the unrestricted statement occurred in the searched scope. Related thermal
and QCS identities, Fock Wigner formulas, and Wigner majorization are documented
in the Library note. The pure-state and common-energy-bound questions have
different hypotheses.

## Route

For each prescribed finite real $N\ge1$ and positive squared threshold $E$,
choose a unit finite packet superposition of the displaced vacuum with absolute
Wigner mass $L>2N-1$. Distinct unordered ternary midpoints give disjoint windows
for the diagonal and oscillatory cross contributions. Gaussian overlap and the
bound $|\cos u|\ge\cos^2u$ give unbounded absolute mass for these normalized
vectors.

Mix the centered thermal kernel of covariance parameter $s\ge1$ with $k$
displaced copies of the pure packet kernel. Write $\theta=t/2$ for Lean's
$t\in[0,1]$. The weights are $1-\theta=1-t/2$ and
$\theta/k=t/(2k)$, with $0\le\theta\le1/2$. The thermal Wigner
mass, squared integral and summed derivative square integral are $1$,
$1/(2\pi s)$ and $1/(\pi s^2)$. Separation yields uniformly small
mass and quadratic errors along the whole weight segment. In the separated
limit the mass is $1-\theta+\theta L$ and the squared gradient ratio
(with the factor $1/2$ in squared QCS) is bounded by $1/s+s\kappa/k$,
where $\kappa$ is the seed's squared QCS. First choose the finite width,
then the finite copy count, then sufficiently large finite separation.
Continuity gives the exact target mass and the strict threshold.

The thermal feature Gram product and normalized packet projections realize
these exact kernels as positive trace-one trace-class operators. The construction
chooses $s>1$ and gives the thermal component positive weight. Its
Hilbert–Schmidt norm is $1/\sqrt{s}$, and the unit packet projections have
Hilbert–Schmidt norm one. The triangle inequality bounds the mixture's
Hilbert–Schmidt norm strictly below one, so its purity is strictly below one.
Joint Schwartz regularity allows three oscillator actions on the output variable, giving a
summable weighted Hermite diagonal. Parseval and the Fourier change of scale
identify the purity and the two squared traces with $2\pi$ times the
corresponding squared integrals. Momentum integration by parts proves the
pairing on Schwartz tests. Fourier transport of graph density extends it to
the full first Schrödinger momentum domain.

Any trace-one state with Hilbert–Schmidt weak commutator extensions has a
strictly positive numerator. If the position commutator vanishes, its bounded
resolvent intertwines with the state. The Hilbert–Schmidt kernel then vanishes
away from the null diagonal, contradicting trace one.

## Falsifier

The criterion requires an actual positive trace-one operator of exact Wigner
absolute mass at every finite real $N\ge1$, with integrable Wigner transform,
finite photon expectation for each witness and squared QCS strictly below
every $E>0$. A mere approximate crossing or unrelated real profile is
insufficient. Nonattainment requires the full first-domain operator
noncommutation argument. The $1/(2\pi)$ Wigner normalization and $2\pi$
trace factors are essential to the source correspondence.

## Evidence

The canonical results are
`D5/S3/Quantum/Analysis/Wigner/ExactSmallQCS.lean`,
`squaredQuadratureValues_infimum`, and
`D5/S3/Quantum/Analysis/Wigner/MixedQCSRatio.lean`,
`exact_wigner_mass_weak_commutator_bound`.
The former gives exactly $\inf\{\mathcal C^2\}=0$ and excludes zero at each
finite real $N\ge1$ in the full first-domain range. The latter constructs
the Schwartz kernels with exact absolute mass, positive purity, trace one,
finite photon expectation and strict numerator bound $2E\operatorname{Tr}\rho^2$.
Its position pairing is on the full first domain. Its momentum pairing
extends by `momentum_commutator_extend_from_schwartz` in
`QuadratureDomains.lean`. The finite photon predicate requires the actual
normalized physical Hermite Hilbert basis with eigenvalues $n+1/2$ and
summability of $n\operatorname{Re}\langle b_n,\rho b_n\rangle$.

## Triage

Tier 1 under §3.6, with the named open-problem resolution admission basis.
The published outlook conjecture asks for an analytic statement over real
levels. The original pre-probe Tier 2 label and subsequent classification
correction remain visible in [#35798](https://github.com/the-omega-institute/trureturing/issues/35798#issuecomment-7254323078).
The four-slot audit gaps for the retained proofs are documented in
[#35859](https://github.com/the-omega-institute/trureturing/issues/35859)
under the §3.9 linked-issue exception.

- **Proved (compiled Lean)**. The squared-QCS value set has zero infimum
  and excludes zero for every finite real $N\ge1$.
- **Proved (compiled Lean)**. For every such $N$ and $E>0$, the concrete
  witness has exact absolute mass, positive purity, finite photon expectation
  and the strict squared-trace bound. The momentum pairing extends to the
  full first domain. Taking $E=\varepsilon^2$ gives $0<\mathcal C<\varepsilon$
  for every positive $\varepsilon$.
- **Derived from those statements and source equations**. The literal
  minimum (130) is unattained. Its infimum interpretation is identically
  zero, which defeats the unrestricted divergence (131) and the finer
  large-$N$ expectation (132).
- **Proved (compiled Lean)**. Arbitrarily large Wigner absolute mass is
  possible for real Schwartz Wigner profiles of normalized pure packet vectors.
  The dilution and separation mechanism allows the mixed-state QCS to tend
  to zero at any exact level, with no common energy bound imposed.
- **Open in this delivery**. The pure-state large-$N$ version and a uniform
  energy-constrained version need separate investigation. Equation (42)–(43)
  in the paper gives squared QCS at least one for finite-domain pure states;
  that source identity is a stated neighboring result.
- **Open in this delivery**. Specific families of nonlinearly squeezed
  vacuum states and their asymptotics, and any universal decoherence-time
  conclusion for the constructed mixed states. The thermal-bath estimate
  (41) concerns large QCS and is not a lifetime theorem for these witnesses.

## ASSUMED-UNVERIFIED

The literature conclusion is limited to the sources searched in the
preregistration. The correspondence with the paper uses the stated position
representation and the full first weak commutator domains. Strict mixedness
follows from the purity estimate in Route. The compiled threshold statement
includes positive purity.
