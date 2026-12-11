---
slug: fokam-souop-bitjoka-2026-clique-degree-forcing
bibkey: fokamsouopbitjoka2026deficiency
doi: 10.48550/arXiv.2611.38617
url: https://arxiv.org/abs/2611.38617v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Products/CayleyIndependence
  - D5/S3/Combinatorics/Graph/CayleyGraphs/SquareGridDegree
---

# Fokam Souop–Bitjoka Problem 3, existence of degree-forcing graphs

## Problem

> Is there, for every $d\geq 3$, a graph of maximum degree at most $d$ that is nontrivially degree-forcing at level $d$?

A graph $F$ qualifies if $\Delta(F)\leq d$ and there is an $N$ such that no connected graph on at least $N$ vertices containing an induced $F$ embeds as an induced subgraph of a finite abelian Cayley graph of degree $d$. The connection set omits zero and is closed under negation. Its cardinality is the degree. [Problem 3](https://arxiv.org/html/2611.38617v1#Thmproblem3) · [Definition 2.1](https://arxiv.org/html/2611.38617v1#S2.Thmtheorem1)

## Motivation

A clique on $d$ vertices consumes $d-1$ edges at every clique vertex in a degree-$d$ host. In an abelian Cayley graph those edges constrain the differences of the clique labels throughout the component. [Connected reduction, Lemma 2.3](https://arxiv.org/html/2611.38617v1#S2.Thmtheorem3)

## Gap

The cyclic class presentation and the finite quotient criterion for prescribed generator orders address whether a given graph embeds. The existence question here asks for a family giving a uniform obstruction by order over all connected graphs containing the chosen induced subgraph. [Cycle presentation](https://arxiv.org/html/2609.01486v3#S9) · [Prescribed generator orders](../Blueprint/D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaPrescribedOrders.md)

## Route

For the image $C$ of a $d$-clique, the difference set $B=C-C$ has cardinality between $d$ and $d+1$. For each $x\in B$, the union of $C$ and $x+C$ fits inside a translate of $B$. Thus $C\cap(x+C)$ has size at least $d-1$. Two such intersections in $C$ meet for $d\geq3$, giving closure of $B$ under subtraction.

When $|B|=d+1$, every generator belongs to $B$. When $|B|=d$, the sole generator outside $B$ is an involution. The component containing the connected graph lies in at most two cosets and has size at most $2d$.

## Falsifier

A connected graph on more than $2d$ vertices containing an induced $K_d$ and admitting an induced embedding into a finite abelian degree-$d$ Cayley graph with $d\geq3$.

## Evidence

The Lean theorem `result` verifies $\Delta(K_d)=d-1$ and bounds the order by $2d$ for finite connected graphs containing an induced $K_d$ and embedding as induced subgraphs into abelian Cayley graphs of degree $d$, including hosts on infinite abelian groups. The bound is attained by a connected host on $\mathbb Z/d\mathbb Z\times\mathbb Z/2\mathbb Z$ with the nonzero horizontal generators and $(0,1)$. The whole host embeds into itself. [Lean source](../D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaCliqueDegree.lean)

## Triage

### What the settlement shows

The least excluded order for $K_d$ is $2d+1$ for each $d\geq3$. At $d=2$, cycles of arbitrarily large order give induced copies of $K_2$ in degree-two abelian Cayley graphs. The question about levels above $\Delta(F)+2$ is separate from this existence result.

## ASSUMED-UNVERIFIED

Historical priority beyond the cited sources remains unverified. [Issue #43500](https://github.com/the-omega-institute/trureturing/issues/43500)
