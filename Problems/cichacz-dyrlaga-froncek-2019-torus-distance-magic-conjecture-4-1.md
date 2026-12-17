---
slug: cichacz-dyrlaga-froncek-2019-torus-distance-magic-conjecture-4-1
bibkey: cichaczdyrlagafroncek2020distancemagic
doi: 10.1016/j.disc.2019.111807
url: https://arxiv.org/abs/1905.04946v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/CartesianProduct/CichaczTorusRefutation.result
---

# Cichacz–Dyrlaga–Froncek Conjecture 4.1

## Problem

> Let $\Gamma$ be an Abelian group of an even order $mn$ with exponent $r$. There exists a $\Gamma$-distance magic labeling of the Cartesian product $C_m\square C_n$ if and only if $2r\min\{f(m),f(n),\gcd(m,n)\}\ge\operatorname{lcm}(m,n)$.

The cycle lengths $m,n$ range over the integers at least three. The group ranges over all finite abelian groups of the specified order. A labeling is a bijection to $\Gamma$ whose sum over each actual open neighborhood equals a common $\mu\in\Gamma$. Section 3 defines $f(s)$ as $s/4$ when $s\equiv0\pmod4$, $s/2$ when $s\equiv2\pmod4$, and $s$ when $s$ is odd. [Labeling definition](https://arxiv.org/pdf/1905.04946v1#page=3) · [Section 3](https://arxiv.org/pdf/1905.04946v1#page=9) · [Conjecture 4.1](https://arxiv.org/pdf/1905.04946v1#page=16)

## Motivation

Theorems 3.1 and 3.2 give nonexistence below numerical thresholds. Conjecture 4.1 asks in particular whether crossing the combined threshold guarantees a labeling for every group in its domain. [Theorem 3.1](https://arxiv.org/pdf/1905.04946v1#page=9) · [Theorem 3.2](https://arxiv.org/pdf/1905.04946v1#page=12)

## Gap

For $C_3\square C_{24}$ take $\Gamma=(\mathbb Z/6\mathbb Z)^2\times\mathbb Z/2\mathbb Z$. Its order is $72=3\cdot24$ and its exponent is $6$. The inputs to the minimum are $3,6,3$, so the conjectured bound is $36\ge24$. Constant neighborhood sums force a repeated label.

## Route

Let $L(i,j)$ be a label, and write $P(i,j)=L(i,j)+L(i+1,j+1)$ with the two coordinates taken modulo $3$ and $24$. The weights of $(i,j+1)$ and $(i-1,j+2)$ are equal. Canceling the common labels at $(i-1,j+1)$ and $(i,j+2)$ gives $P(i,j)=P(i-2,j+2)$. Three iterations give $P(i,j)=P(i,j+6)$.

Let $a_t=L(t\bmod3,t\bmod24)$ and $b_t=a_t+a_{t+1}$. The pair sums $b_t$ have period six. The alternating sum $-b_t+b_{t+1}-b_{t+2}+b_{t+3}-b_{t+4}+b_{t+5}$ equals $a_{t+6}-a_t$. The increment is the same in each block of six steps. Summing six blocks gives $a_{36}-a_0=0$ by the exponent of $\Gamma$. The vertices at positions $36$ and $0$ are $(0,12)$ and $(0,0)$, so injectivity fails.

## Falsifier

A bijection with constant open-neighborhood sums for this graph and group would invalidate the obstruction. The witness also depends on the product's actual four-neighbor lists, the exact group order and exponent, the criterion inequality, and the distinctness of the two forced equal-label vertices.

## Evidence

The Lean statement `claim` encodes the full biconditional, using `SimpleGraph.cycleGraph`, `SimpleGraph.boxProd` and `neighborFinset`. Its designated negation is `D5/S3/Combinatorics/Graph/CartesianProduct/CichaczTorusRefutation.result`. The proof derives the diagonal recurrence from two vertex weights and uses additive cancellation to obtain the collision. [Issue #44232](https://github.com/the-omega-institute/trureturing/issues/44232)

## Triage

Tier 1. This witness refutes the sufficient direction of the biconditional for the specified pair of cycles and label group.

## ASSUMED-UNVERIFIED

The targeted source and literature search recorded for this conjecture did not locate an earlier settlement. Priority beyond that search remains unverified. [Issue #44232](https://github.com/the-omega-institute/trureturing/issues/44232)
