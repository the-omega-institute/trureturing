---
slug: tsukamoto-tsutaya-yoshinaga-2020-linear-index-growth
bibkey: tsukamototsutayayoshinaga2020indexgrowth
doi: null
url: https://arxiv.org/abs/2012.15372v1
triage: wall
motivation_gids:
  - D5/S1/Dynamics/Shadowing/ObservationFactor
---

# Linear periodic index growth

## Problem

Tsukamoto, Tsutaya, and Yoshinaga ask in Problem 7.1 for a fixed-point-free
compact metrizable dynamical system $(X,T)$ with
$\operatorname{ind}_p P_p(X)\ge Cp$ for every sufficiently large prime $p$.
They also ask about coindex and connectivity.
[Problem 7.1](https://arxiv.org/html/2012.15372v1#S7)

## Motivation

A linear coindex bound attains the order of the general linear upper bound
for index, and quantifies the known divergence for symbolic circle systems.

## Gap

Theorem 1.3 of Shi and Tsukamoto gives coindex divergence via an inverse
limit and explicitly leaves its rate undetermined.
[Divergent coindex sequence](https://arxiv.org/abs/2103.11654v1)

## Route

Let $L$ be the independence complex of the cycle of odd prime length $p$.
For a point of its realization with barycentric coordinates $w_j$, put
$t_j=1-pw_j$. Define $R$ by $(Rw)_j=w_{j-1}$ and set
$F(w)=p^{-1}\sum_{j=0}^{p-1}jt_j$. Since $\sum_j t_j=0$, direct
reindexing gives $F(Rw)-F(w)=-t_{p-1}$. The orbit name $[F(R^j w)]$ in
$\mathbb R/2\mathbb Z$ is periodic and has successive differences
$[-t_{p-1-j}]$. At least one of every two adjacent coordinates has
$w_j=0$, since the positive support is independent. One of every two
adjacent increments is therefore antipodal. The orbit name belongs to
the fixed-point-free circle shift $\mathcal Y$ of Section 5.2.
[Kozlov's cycle recurrence, as reproved by Adamaszek](https://arxiv.org/pdf/1106.6250v4#page=4)

For connectivity, take a sphere of dimension $d_p=\lfloor(p-2)/3\rfloor$
at each prime $p\ge5$. The sphere is the join of boundaries of regular
$p$-gons, with the diagonal rotation. For each $1\le j<p$, equivariantly
extend a map from the sphere with the $j$th power of the rotation to
$|L|$, and compose with the orbit-name map into $\mathcal Y$.
Embed the spheres at isolated tags $1/p$ in a compact product using
these observations and an injective coordinate readout. At tag zero,
sampling observation $j$ at times divisible by $j$ still yields a
name in $\mathcal Y$. A point fixed by the $j$th shift would give a
constant name there. Thus the zero-tag layer has no periodic points.

## Falsifier

The proof requires the realization of $L$ to have the stated connectivity
and every output orbit to meet the adjacent-increment condition.
Each prime fixed set in the tagged compactification must contain
precisely the sphere at its prime tag.

## Evidence

The cyclic orbit-name map from $|L|$ into $P_p(\mathcal Y)$
is equivariant. The cycle recurrence gives $(d-1)$-connectivity for $d=\lfloor(p-2)/3\rfloor$.
Extend a map from the free join model
$E_{\lfloor(p-2)/3\rfloor}\mathbb Z_p$ over its simplices.
[Proof and request #1016](https://github.com/the-omega-institute/trureturing-requests/issues/1016)

## Triage

The analytic construction gives a coindex and index lower bound of
$\lfloor(p-2)/3\rfloor$ in the same circle shift for every odd prime.
In the tagged system, $P_p(X)$ is equivariantly homeomorphic to
$S^{d_p}$ and has connectivity $d_p-1$. This gives linear growth
for all three invariants within one system. The same construction
transfers any attainable prime coindex lower bounds $d_p$ to
connectivity lower bounds $d_p-1$ in a fixed-point-free system.

## ASSUMED-UNVERIFIED

The independence-complex construction, equivariant extension and
compactification await Lean verification.
