---
slug: alvarez-et-al-2026-cyclic-snap-rate-monotonicity
bibkey: alvarezetal2026cyclicsnap
doi: null
url: https://arxiv.org/abs/2611.37654v1
triage: theorem
motivation_gids:
  - D5/S3/Zeros/CyclicSnapMonotonicity.C_N_lt_succ
---

# Strict monotonicity of the cyclic-snap convergence factor

## Problem

Alvarez, Chen, Dietrich, Miller, Lee, Weinreich and Zhao,
*The dynamics of cyclic snap on polygons*, arXiv:2611.37654v1, §4(f), p. 11,
ask whether the convergence factor increases with the number of vertices.
[Published question](https://arxiv.org/html/2611.37654v1#S4.I1.i6)

> We suspect that the convergence rate $C_N$ increases in $N$, but we did not
> find a proof. Intuitively, it seems reasonable to guess that increasing the
> number of vertices causes more lag time for the convergence phenomenon to
> take effect.

Section 3 defines $C_N$ as the maximal complex root modulus of
$P_N(X)=2X^{N-2}+\sum_{j=0}^{N-3}X^j$. The strict reading is
$\forall N\in\mathbb N,\ 3\le N\implies C_N<C_{N+1}$.
[Polynomial](https://arxiv.org/html/2611.37654v1#S3.Thmthm2) · [Factor](https://arxiv.org/html/2611.37654v1#S3.Ex47)

| Source clause | Lean counterpart |
| --- | --- |
| Every polygon size $N\ge3$ | Natural `N` and premise `3 ≤ N` |
| Leading coefficient $2$ and degrees $0$ through $N-3$ in the remaining sum | `snapPoly (N - 2)` uses `C 2 * X ^ (N - 2)` and all indices in `Finset.range (N - 2)` |
| Maximum over all complex roots | `C_N N` takes the supremum of the norms of all complex roots. For $N\ge3$ the supremum is attained. |
| Increasing per-update convergence factor | `C_N N < C_N (N + 1)` |

## Motivation

The source establishes $0<C_N<1$ and $C_N\to1$. Strict monotonicity
strengthens its asymptotic comparison to every adjacent pair of polygon
sizes. The open claim was registered with its strict interpretation.
[Preregistration #36352](https://github.com/the-omega-institute/trureturing/issues/36352)

## Gap

The tier-1 literature screen in #36352 covers the identified arXiv version,
the authors' code, arXiv, bibliography searches, MathOverflow, GitHub and
fixed-trinomial root results by Theobald–de Wolff and
Čermák–Fedorková–Jánský. It found no exact cross-degree settlement in the
searched scope. A fixed-parameter root classification from 2022 remained
unread. [Literature screen](https://github.com/the-omega-institute/trureturing/issues/36352)

## Route

Multiplying $P_N(\lambda)$ by $\lambda-1$ gives
$2\lambda^{N-1}-\lambda^{N-2}-1$. Polynomial roots are distinct from
$0$ and $1$. Writing $z=1/\lambda$ and $m=N-1$ gives the equivalent
equation $z^m=2-z$, with $z\ne1$. At $m=2$ the reciprocal root is $-2$.
For $m=3$, $(-1+i\sqrt7)/2$ has modulus $\sqrt2<2$ and satisfies the
new equation.

For $m\ge3$, every reciprocal root other than $1$ has radius in $(1,2)$.
Conjugation lets us take its argument in $[0,\pi]$. Define

$$
\theta_m(r)=\arccos\frac{4+r^2-r^{2m}}{4r},\qquad
\Phi_m(r)=(m-1)\theta_m(r)+
\arg\bigl(2e^{i\theta_m(r)}-r\bigr).
$$

At an old root of radius $r$, the phase is a positive multiple of $2\pi$.
At the same radius the new phase exceeds $2\pi$. If $\theta_{m+1}(r)<\pi$,
the new angle is strictly larger because $r>1$, and the shifted argument
is strictly increasing on $[0,\pi]$ for fixed $r<2$. If
$\theta_{m+1}(r)=\pi$, the new phase is $(m+1)\pi>2\pi$.
The new phase is continuous from $1$ to $r$ and vanishes at $1$.
A crossing of $2\pi$ at an interior radius gives a genuine root:
its angle lies strictly between $0$ and $\pi$, so the arccos argument is
in $(-1,1)$ and the modulus equation holds there. Inverting this root
gives a root of $P_{N+1}$ of larger modulus than the original root of $P_N$.
Applying this to a maximizer proves strict increase.

## Falsifier

An adjacent equality or descent for any integer $N\ge3$ would contradict
the strict comparison. A mismatch in the polynomial, the root set or
the unit of an update would invalidate the identification with §4(f).
A prior settlement would invalidate the literature gap.

## Evidence

The settling GID is `D5/S3/Zeros/CyclicSnapMonotonicity.C_N_lt_succ`.
The theorem has one natural-number parameter and the lower bound on
that parameter. Its private proof establishes attainment, root
inversion and a strict improvement for every root. The module uses
Mathlib complex analysis, polynomial roots and the intermediate value
theorem. The admission basis is `open-problem-resolution` for #36352, with
the Scribe resolution kind `Proved`. The uniform argument uses
`utility: none`. The cubic root supplies the initial step of the proof.

## Triage

### What the settlement shows

| Result | Status and scope |
| --- | --- |
| Strict increase of $C_N$ | Proved by `D5/S3/Zeros/CyclicSnapMonotonicity.C_N_lt_succ` for every $N\ge3$. This also entails weak monotonicity. |
| Larger successor root for each original root | Proved by the private `root_has_larger_successor` in `D5/S3/Zeros/CyclicSnapMonotonicity`. The crossing argument applies to each old root, including a root of maximal modulus. |
| Comparing factors over entire sweeps | Outside the theorem. A sweep takes $N$ updates, so its factor is $C_N^N$. |
| Quantitative size of the adjacent gap | Open here. The phase crossing gives strict improvement without an explicit gap estimate. |

Strict increase supplements Proposition 3.4, which gives the limit of
the same factors, with an ordering valid at each finite vertex count.

## ASSUMED-UNVERIFIED

The literature search is bounded by the sources in #36352. The
absence of a settlement outside that scope remains unverified.
