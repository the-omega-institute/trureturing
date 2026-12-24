---
slug: darses-probabilistic-nyman-beurling
bibkey: darses2026pnb
doi: 10.48550/arXiv.2612.18792
url: https://arxiv.org/abs/2612.18792v1
triage: theorem
motivation_gids:
  - D5/S3/Zeros/GRH.riemannHypothesis
---

# Darses’s probabilistic Nyman–Beurling model

## Problem

In *Study GRH via pNB (S’il vous plaît)*, Sébastien Darses asks whether a
model $(X_{k,\alpha},T_\beta)$ satisfies (3) and (4), with (6) and (7)
unconditional. All limits use the same sequence of parameter pairs.
The model and distance are defined on p. 1, the Mellin conditions appear
in Lemma 3.1 on p. 2, and the strict Gram comparison, product condition,
and question appear in §4 on p. 3. [arXiv:2612.18792v1, pp. 1–3](https://arxiv.org/pdf/2612.18792v1)

## Motivation

Darses’s Lemma 3.1 derives zeta nonvanishing from pNB and the two Mellin
conditions. The construction uses the frozen theorem
`riemannHypothesis : RiemannHypothesis` in `D5.S3.Zeros.GRH` to
exclude zeta zeros in $1/2<\Re(s)<1$ for condition (4).

## Gap

The model must combine strictly decreasing positive distances to the
successive spans with a vanishing weighted product and the two Mellin
conditions. Taking the finite target $q=e_1-2e_2$ itself makes the
target-augmented Gram determinant zero at index two. Supported
approximants to $q$ allow the strict comparison at every positive index.

## Route

Take one point of mass one and $X_{k,\alpha}=1/k$ for $k\ge1$ and
$\alpha>0$. For $n\ge1$ the maximum $\Theta_n$ is one, so the event
$\Theta_n\le1$ has probability one. Evaluating at the point identifies
the real product $L^2$ isometrically with real $L^2(0,\infty)$.
Write $e_k(t)=\{1/(kt)\}$, $V_j=\operatorname{span}(e_1,\ldots,e_j)$, and
$\delta_j(f)=d(f,V_j)^2$ in this half-line space.

The tail of $q$ cancels, and $q\in V_2\setminus V_1$. The sequence $f_m$
vanishes almost everywhere off $(0,1)$, converges to $q$ in half-line
norm, and satisfies $0<\delta_{j+1}(f_m)<\delta_j(f_m)$ for every
$m,j\ge0$. For $\beta>0$, set $T_\beta=f_{\lfloor\beta\rfloor}$ and
use $(\alpha(n),\beta(n))=(1,n)$ for $n\ge1$.

- **(6)** With $A_j$ the Gram determinant of the target and the first
  $j$ dilations, and $B_j$ the determinant of those dilations alone,
  both determinants are positive and $A_j/B_j=\delta_j(T_\beta)$.
  Taking $a_j=A_j/A_{j-1}$ and $b_j=B_j/B_{j-1}$ attains both weak
  bounds, while $a_j<b_j$ follows from strict distance decrease.
  The choice $\varepsilon_j=1-a_j/b_j$ lies in $(0,1)$ and gives
  $a_j=(1-\varepsilon_j)b_j$.
- **(7)** All factors at stage $n$ use $f_n$. The weighted product
  telescopes to $\|f_n\|^2\delta_n(f_n)/\delta_1(f_n)$.
  For $n\ge2$, $\delta_n(f_n)\le\|f_n-q\|^2\to0$, and
  $\delta_1(f_n)\to\delta_1(q)>0$. The weighted product tends
  to zero and bounds $\delta_n(f_n)$ from above, giving pNB.
  Both (6) and (7) hold independently of zeta nonvanishing.
- **(3)** Both tail expectations vanish at each stage. For every
  fixed $s$ with $1/2<\Re(s)<1$, the Mellin kernel is square-integrable
  on $(0,1)$, which gives integrability of the target pairing.
- **(4)** The event-restricted Mellin expectation reduces to the full
  Mellin integral of $f_n$. By continuity of the pairing on the unit
  interval, its limit is $(2^{1-s}-1)\zeta(s)/s$. In the strip,
  $|2^{1-s}|=2^{1-\Re(s)}>1$ and $s\ne0$, so the limiting modulus
  is positive exactly when $\zeta(s)\ne0$. The frozen theorem supplies
  this nonvanishing. Lemma 3.1 applied to this model recovers the same
  strip nonvanishing.

## Falsifier

A zero Gram determinant or an equality $a_j=b_j$ at any positive step
would fail (6). A positive liminf of the weighted product would fail (7).
For the chosen $q$, a zero of $\zeta(s)$ with $1/2<\Re(s)<1$ would give
a zero limiting Mellin modulus and fail (4).

## Evidence

`D5/S3/Observer/Hilbert/DarsesProbabilisticNymanBeurling.conditions`
states all four clauses for the common model and sequence.
`D5/S3/Observer/Hilbert/DarsesSupportedTargets.targets_tendsto` and
`D5/S3/Observer/Hilbert/DarsesSupportedTargets.targets_squaredDistance`
give convergence and strict decrease for the supported approximants.

## Triage

External named theorem question in §4. The construction gives one model
satisfying the requested clauses.

## ASSUMED-UNVERIFIED

The versioned source is arXiv:2612.18792v1. Independent follow-up
literature and publication priority have not been verified.
