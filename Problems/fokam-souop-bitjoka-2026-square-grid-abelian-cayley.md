---
slug: fokam-souop-bitjoka-2026-square-grid-abelian-cayley
bibkey: fokamsouopbitjoka2026doublestar
doi: 10.48550/arXiv.2611.38607
url: https://arxiv.org/abs/2611.38607v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Products/CayleyIndependence.cayley_adj_iff
---

# Fokam Souop–Bitjoka square-grid Cayley hosts

## Problem

> Is $\eta(P_r\square P_r)=r(r+2)$ for all $r\geq3$?

The minimum ranges over finite abelian groups $A$ and symmetric subsets $S$ of $A$ omitting zero. The injection into the Cayley graph must preserve and reflect adjacency. [Problem 6](https://arxiv.org/html/2611.38607v1#Thmproblem6) · [Definition 1.1](https://arxiv.org/html/2611.38607v1#S1.Thmtheorem1)

## Motivation

The proposed minimum differs from the grid’s $r^2$ vertices by $2r$. The paper’s cyclic construction attains the proposed value for all $r\geq3$. [Proposition 4.4](https://arxiv.org/html/2611.38607v1#S4.Thmtheorem4) · [Preregistration #38655](https://github.com/the-omega-institute/trureturing/issues/38655)

## Gap

The authors report exact values for $r=3,4$. The remaining lower bound is for all $r\geq5$. [Reported values](https://arxiv.org/html/2611.38607v1#S4.p8)

## Route

For degree-four hosts with $r\geq4$, every interior grid vertex uses all neighbors of its host label. The common neighbors of opposite pairs and elementary squares force affine coordinates. Inducedness confines integer relations between coordinate increments in the box $[-r,r]^2$ to the origin and possible corners. A square or a tilted rectangle then supplies at least $r(r+2)$ distinct host labels. For $r\geq5$, among hosts of higher degree and order below $r(r+2)$, the edge boundary inequality leaves only a possible host of order 34 and degree five at $r=5$. Exact search over the cyclic order-34 model eliminates it. At $r=4$, handshaking excludes the only higher-degree candidate below order 24. A separate search and small-group classification establish the reported side-three lower bound.

The cyclic witness is the authors' construction. Label the vertex $(i,j)$ by $i+(r+1)j$ in $\mathbb Z/(r(r+2))$ and use the connection set $\{\pm 1,\pm(r+1)\}$. [Proposition 4.4](https://arxiv.org/html/2611.38607v1#S4.Thmtheorem4)

## Falsifier

An induced square grid in an admissible finite abelian Cayley host of order smaller than $r(r+2)$ would disprove the equality.

## Evidence

The Lean theorem `result` gives the induced cyclic witness of exact order and the universal lower bound, with a connection set of type `Set A` in an arbitrary finite additive commutative group. [Lean source](../D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaSquareGrid.lean) · [Library note](../Library/CayleyGrowth/fokamsouopbitjoka2026doublestar.md#square-grids)

## Triage

Tier 1. The proof covers all $r\geq3$ and establishes the previously open range $r\geq5$. For $r\geq4$, the degree-four argument gives affine coordinates and a lower bound even when the ambient Cayley graph is disconnected. At $r=3$, affine rigidity fails in the degree-four host $(\mathbb Z/2\mathbb Z)^4$ with the four unit vectors as its connection set. The product of the two induced paths $00\to10\to11$ in the two coordinate squares has nine distinct labels and adjacency exactly when one bit differs. A constant affine increment would force $(0,0)$ and $(2,0)$ to have equal labels, since twice every group element is zero. The full minimum theorem includes $r=3$ through a separate argument.

## ASSUMED-UNVERIFIED

Historical priority beyond the sources searched in the preregistration remains unverified. [Preregistration #38655](https://github.com/the-omega-institute/trureturing/issues/38655)
