---
slug: mojallal-2026-q62-connected-zero-forcing-gap
bibkey: mojallal2026two
doi: null
url: https://arxiv.org/abs/2612.08785v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/ZeroForcing/MojallalBoundedDegreeGap.unbounded_connected_degree_le_fifteen_zeroForcing_sub_fortPacking
---

# An unbounded zero-forcing gap on connected graphs of maximum degree at most 15

## Problem

Seyed Ahmad Mojallal asks in Question 6.2, §6, printed p. 17 of arXiv:2612.08785v1. [Question 6.2](https://arxiv.org/pdf/2612.08785v1#page=17)

> Is $Z(G)-ft(G)$ unbounded among connected graphs satisfying $Z^*(G)=Z(G)$?

Yes. For every $B\in\mathbb{R}$ there is a finite connected simple graph $G$ satisfying
$\deg_G(v)\le 15$ for every vertex $v$ and both of the following relations on that same graph.

$$
\begin{gathered}
Z^*(G)=\bigl(Z(G):\mathbb{R}\bigr),\\
B<\bigl(Z(G):\mathbb{R}\bigr)-\bigl(ft(G):\mathbb{R}\bigr).
\end{gathered}
$$

## Motivation

A fort is a nonempty vertex set such that every vertex outside it has zero or at least two neighbors in it. The fort number $ft$ is the maximum number of pairwise disjoint forts. Ordinary zero forcing lets a black vertex with a unique white neighbor turn that neighbor black. The number $Z$ is the minimum size of an initial black set that can color the whole graph. Fractional zero forcing $Z^*$ is the infimum of total nonnegative real vertex weight subject to each fort receiving weight at least one. Requiring the inequality only for inclusion-minimal forts gives the same feasible weights because every fort contains a minimal one. [Definitions and equation (2.1), §2](https://arxiv.org/pdf/2612.08785v1)

## Gap

Theorem 5.2 with $b=0$ achieves equality and an unbounded gap with disjoint copies of the seed. A union of two or more copies is disconnected. Joining gadgets along a path gives connected witnesses with a uniform degree bound. [Theorem 5.2](https://arxiv.org/pdf/2612.08785v1#page=16) · [Bounded-degree problem #41887](https://github.com/the-omega-institute/trureturing/issues/41887)

## Route

Start with the eleven-vertex seed $G_{2,2}$ of Figure 2. Its parameter triple $(ft,Z^*,Z)$ is $(1,2,2)$ by Corollary 4.6. Inside the proof of the family’s parameters, a finite check shows that every seed fort contains one of eighteen listed sets. The listed sets intersect pairwise and each meets the transversal $\{\alpha,x_1\}$. Giving coefficient $1/2$ to each of four fort inequalities lower-bounds the cost of a fractional cover by two, since each vertex occurs at most twice. The indicator of the transversal attains two. [Figure 2](https://arxiv.org/pdf/2612.08785v1#page=11) · [Corollary 4.6](https://arxiv.org/pdf/2612.08785v1#page=13)

In each of $k$ seed copies, add an apex adjacent to every seed vertex and to two new private leaves. The seed has no isolated vertices. Its old minimal forts stay minimal, and the only new minimal fort is the private leaf pair. The added disjoint constraint increases each of $ft$, $Z^*$ and $Z$ by one. Disjoint union adds the values of the $k$ gadgets by the additivity laws in Lemma 2.2. [Lemma 2.2](https://arxiv.org/pdf/2612.08785v1#page=3)

Join consecutive apices by edges. A fort containing an apex must contain both its private leaves, whose pair is a proper subfort. Hence minimal forts avoid the apices. An edge between apices leaves all adjacencies to the members of such a set unchanged, so the minimal forts and all three parameters stay the same. The apex path connects the gadgets. Each vertex has at most thirteen neighbors inside its gadget and at most two more along the path.

For every positive integer $k$ the resulting graph $G_k$ is connected and satisfies

$$
\begin{gathered}
|V(G_k)|=14k,\qquad \deg_{G_k}(v)\le 15\quad(v\in V(G_k)),\\
ft(G_k)=2k,\qquad Z^*(G_k)=\bigl(Z(G_k):\mathbb{R}\bigr)=3k.
\end{gathered}
$$

The real difference is $k$. Given $B\in\mathbb{R}$, choose a natural $n>B$ and take $k=n+1$.

## Falsifier

A seed fort containing none of the eighteen listed sets would refute the seed containment check. A minimal fort containing an apex after the path is added would refute the preservation argument. A vertex of degree greater than 15 or a fractional cover of cost below $3k$ would refute a claimed property of $G_k$. For any proposed uniform upper bound $B$, the witness with $k>B$ has real gap $k$.

## Evidence

The settling declaration is `D5/S3/Combinatorics/Graph/ZeroForcing/MojallalBoundedDegreeGap.unbounded_connected_degree_le_fifteen_zeroForcing_sub_fortPacking`. For each real $B$ it returns a vertex type $V$, witnesses $f$ for finite enumeration and $d$ for decidable vertex equality, a simple graph $G$ on $V$, and a witness $a$ for decidable adjacency. The four conjuncts give connectedness, the pointwise degree bound, equality of fractional forcing with the real cast of ordinary forcing, and the strict gap with both natural numbers cast before subtraction. [Endpoint](../D5/S3/Combinatorics/Graph/ZeroForcing/MojallalBoundedDegreeGap.lean) · [Source note](../Library/LinearAlgebra/mojallal2026two.md)

The declaration `MojallalBoundedDegreeGap.graph_values` gives the three parameter values simultaneously. The vertex type has $k$ indices with fourteen vertices at each index. The apex-edge argument uses `isMinimalFort_iff_of_privateLeaves`, and `parameters_eq_of_minimalForts` transfers the three values. A minimum ordinary fort transversal gives a fractional cover attaining the common value by its indicator. [Apex connections](../D5/S3/Combinatorics/Graph/Forts/ApexConnections.lean) · [Fort parameters](../D5/S3/Combinatorics/Graph/Forts/FortParameters.lean)

The scoped endpoint binding returned `declared_validated` in the saved probe. The 9 bounded public support registrations are pending and their theorem-specific gaps are tracked in [issue #41913](https://github.com/the-omega-institute/trureturing/issues/41913). The 25 shared public support registrations are pending and their theorem-specific gaps are tracked in [issue #41879](https://github.com/the-omega-institute/trureturing/issues/41879).

## Triage

The bounded-degree theorem answers Question 6.2 by exhibiting an unbounded gap within the subclass of finite connected simple graphs with maximum degree at most 15. The witness family has gap exactly $k$ on $14k$ vertices.

## ASSUMED-UNVERIFIED

Literature priority for the bounded-degree construction beyond the cited sources remains unverified.
