---
slug: rabiei-iranmanesh-2026-connected-cayley-density
bibkey: rabieiiranmanesh2026connectedcayley
doi: 10.48550/arXiv.2611.26732
url: https://arxiv.org/abs/2611.26732v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity.result
---

# Rabiei–Iranmanesh connected Cayley density

## Problem

Zahra Rabiei and Mohammad A. Iranmanesh, *Connected Cayley Approximation of Power Graphs of Finite Groups*, arXiv:2611.26732v1, ask after Table 1 on printed page 14.

> Open problem. Let $p$ and $q$ be distinct primes, and let $1 ≤ u ≤ v$ and $a ≥ 1$. Find a closed formula for the connected intersection density $\rho_{\mathrm{gen}}((C_{p^u} × C_{p^v}) × C_{q^a})$ in terms of $p, q, u, v, a$.

Definition 1.4 on printed page 2 maximizes the fraction of Cayley edges present in the ordinary undirected power graph over inverse-closed generating sets that omit the identity. [Open problem, p. 14](https://arxiv.org/pdf/2611.26732v1#page=14) · [Definition 1.4, p. 2](https://arxiv.org/pdf/2611.26732v1#page=2) · [Library note](../Library/FiniteGroups/rabieiiranmanesh2026connectedcayley.md)

## Motivation

The target is a parameter-only formula for all distinct primes $p,q$ and natural $u,v,a$ with $1 \le u \le v$, $2 \le v$, and $1 \le a$. The finite maximum follows the form of the paper's closed evaluations in Theorems 4.3 and 5.3. AFTD OP-2165 gives the formula when $u=v=1$ for all admissible $p,q,a$. [Preregistration #35952](https://github.com/the-omega-institute/trureturing/issues/35952) · [AFTD OP-2165](https://github.com/rainwangphy/aftd-platform/blob/e320ff3782e07ab5342bb0eae67c05f916223a3a/web/blog/2026-11-27-op-2165.json)

## Gap

The paper's Appendix A searches group elements and inverse orbits with a subgroup-state recurrence. The search documented in #35952 found the AFTD settlement of the elementary abelian square case and no parameter-only answer for $v \ge 2$ in the sources it inspected. The related Chattopadhyay–Panigrahi paper studies relationships between power graphs and other graph constructions. [Appendix A](https://arxiv.org/pdf/2611.26732v1#page=14) · [Literature check](https://github.com/the-omega-institute/trureturing/issues/35952) · [Chattopadhyay–Panigrahi](https://doi.org/10.1016/j.joems.2015.01.004)

## Route

Set $P=C_{p^u}\times C_{p^v}$, $Q=q^a$, $G=P\times C_Q$, $N=p^{u+v}Q$ and $W=p^vQ$. For $s\ne 0$, its weight is the number of $x\in G$ for which $\langle x\rangle$ and $\langle x+s\rangle$ are comparable under inclusion. Proposition 1.2 gives two directed representations per shared undirected edge, including when $s=-s$. Thus an admissible set $S$ has density $\sum_{s\in S}c_G(s)/(N|S|)$.

Write $n_+=\max(n,0)$. For primary order $p^r$ and height $h$, the height is the greatest $h$ with the displacement in $p^hP$. For $1\le r\le v$ and $0\le h<v$, put

$$
E_{r,h}=p^{\min(r,(u-h)_+)+\min(r,(v-h)_+)},\qquad
\mu_{r,h}=(E_{r,h}-E_{r-1,h})-(E_{r,h+1}-E_{r-1,h+1}),
$$

$$
C_{r,h}=p^r+(p-1)p^{r-1}\sum_{j=1}^{h}p^{\min(j,u)+\min(j,v)}.
$$

Use the same $E$ formula for $r=0$ and $h=v$. The nested differences count exact order and exact height. Put $\nu_0=1$ and $\delta_0=0$. At $1\le b\le a$, use $\nu_b=(q-1)q^{b-1}$ and $\delta_b=q^{b-1}$. Coprime orders split the cyclic subgroups into coordinate factors. A strict increase in one factor and a strict decrease in the other obstruct comparability. Removing both disjoint cases gives the exact weight $w_{r,h,b}=QC_{r,h}-2p^{r-1}\delta_b$.

Let $I$ be the triples with $1\le r\le v$, $1\le h<v$, $0\le b\le a$ and $\mu_{r,h}>0$. Let $L=\{N\}\cup\{w_{r,h,b}:(r,h,b)\in I,\ w_{r,h,b}>W\}$. For $t\in L$, put

$$
M(t)=Q-1+\sum_{I,\,w\ge t}\mu_{r,h}\nu_b,\qquad
Z(t)=N(Q-1)+\sum_{I,\,w\ge t}\mu_{r,h}\nu_bw_{r,h,b},
$$

where each sum runs over triples. The pure nonzero cyclic displacements contribute the first terms. Let $B$ contain $(4,4W)$ and also $(3,2W+2Q)$ when $p=2$ and $u=1$. The result is the exact rational identity

$$
\rho_{\mathrm{gen}}(G)
 =\max_{t\in L,\ (k,\beta)\in B}
 \frac{Z(t)+\beta}{N(M(t)+k)},
 \qquad |L\times B|\le 2(1+v(v-1)(a+1)).
$$

The primary reductions of any generating set span $P/pP$. Two independent reductions come from distinct inverse orbits of primitive displacements. Their weights are bounded by $W$. A primitive involution is possible only when $p=2$ and $u=1$, has weight $2Q$, and has zero second reduction, so at most one occurs in the selected pair. The two patterns give the attainable standard representatives. Comparing sums of excesses above the maximizing average leaves a single weight threshold and one standard pattern. Each candidate is attained by an inverse-closed generating set.

## Falsifier

The equality and candidate bound must both hold for every preregistered parameter. A proof using enhanced adjacency, omitting one strict direction in the product correction, missing the exceptional size-three pattern, or proving equality only for sampled groups would fail the target.

## Evidence

The Lean theorem `RabieiConnectedCayleyDensity.result : claim` establishes the equality and bound together. The supporting theorems `card_order_height`, `weight_layer` and `weight_pure_cyclic` give the exact counts used by the optimization. The two modules have separate frozen state records. The Reg mirrors validate the settlement theorem and seven supporting theorems by source equivalence. The theorem's axiom closure consists of `propext`, `Classical.choice` and `Quot.sound`. [Settlement source](../D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity.lean) · [Local counts](../D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights.lean) · [Blueprint](../Blueprint/D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity.md)

## Triage

Tier 1. The admission basis is `open-problem-resolution` under preregistration #35952. The decisive proof steps are the order-and-height count, the opposite-direction correction, and the threshold reduction using two independent primary directions.

### What the settlement shows

- Proved for $v\ge2$. The exact density is a maximum of parameter-indexed rational numbers over at most $2(1+v(v-1)(a+1))$ candidates. Each candidate has an attaining connection set.
- The remaining published parameters have $u=v=1$. Combining the new theorem with AFTD OP-2165 covers every parameter in the published question. The elementary abelian square formula and its proof are due to AFTD OP-2165. [AFTD Lean theorem](https://github.com/rainwangphy/aftd-platform/blob/e320ff3782e07ab5342bb0eae67c05f916223a3a/lean/AFTD/Kb/Tcs/ConnectedIntersectionDensityElementaryAbelianSquareTimesCyclic.lean#L591)
- The parameter formula replaces the need to run the paper's subgroup-state search for this family. Sharpness of the candidate count and extensions to more primary factors are open here.

## ASSUMED-UNVERIFIED

The public literature search is bounded by the sources listed in #35952. Exhaustive historical priority remains unverified. [Search record](https://github.com/the-omega-institute/trureturing/issues/35952)
