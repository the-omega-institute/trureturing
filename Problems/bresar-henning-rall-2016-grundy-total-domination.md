---
slug: bresar-henning-rall-2016-grundy-total-domination
bibkey: bresarhenningrall2016totaldomination
doi: 10.1016/j.disc.2016.01.017
url: https://arxiv.org/abs/1601.07525
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/SubQuorum/C4RepresentativeBounds.pair_packing
---

# Brešar–Henning–Rall’s uniform lower-bound question

## Problem

ArXiv v1 §9, p. 18, Question 1 asks whether there is a positive real
$c$ such that $\gamma_{\rm gr}^t(G)\ge c|V(G)|$ for all finite
bipartite graphs without four-cycles and with minimum degree at least
two. The paper defines a legal sequence to have distinct vertices and
a fresh open neighbor from the second position onward. A total
dominating sequence additionally covers all vertices by open
neighborhoods. The Grundy total domination number is the maximum
length over total dominating sequences.
[Definition](https://arxiv.org/pdf/1601.07525v1#page=2) ·
[Question 1](https://arxiv.org/pdf/1601.07525v1#page=18)

## Motivation

The graphs discussed immediately before Question 1 exclude a uniform
lower bound for open twin-free bipartite graphs. The authors note that
every vertex in those constructions belongs to a four-cycle.
[Section 9](https://arxiv.org/pdf/1601.07525v1#page=18)

## Gap

The numbered question adds a four-cycle exclusion. A small legal
sequence bound on an unbounded family of regular incidence graphs
answers it while retaining minimum degree at least two.

## Route

Use two copies of $\mathbb F_p^2$ for points $(x,y)$ and nonvertical
lines $(a,b)$, with adjacency $y=ax+b$. Each vertex has degree $p$
and two distinct points share at most one line. This makes the graph
bipartite and four-cycle-free. With no isolated vertices, an open
neighbor also supplies the witness at the first position.

For one bipartition side, cut its chosen vertices into a prefix of
length $t$ and a suffix of length $s$. Fresh neighbors of the suffix are
distinct and all avoid the prefix. If $d_z$ counts the neighbors of $z$
in the prefix, regularity gives $\sum_z d_z=pt$. The four-cycle
exclusion gives $\sum_z d_z(d_z-1)\le t(t-1)$. Thus
$\sum_z(pd_z-t)^2\le p^2(p-1)t$. The $s$ suffix witnesses contribute
$st^2$, so $st\le p^2(p-1)$, including the case $t=0$.
Cutting each side in half gives $M^2\le16p^3$ for the full legal
sequence length $M$. The longest total dominating sequence is attained.
For every $c>0$ choose a prime $p>4/c^2$ to obtain
$\gamma_{\rm gr}^t(G)<c(2p^2)$.

## Falsifier

A legal sequence of length $M$ on this graph with $M^2>16p^3$ would
contradict the bound. A degree below two or a four-cycle in the
chosen graph would invalidate its use as a witness.

## Evidence

The result is the closed negation of the uniform lower bound. The proof
uses affine-line uniqueness and the four-cycle-free pair-packing bound.
[Lean proof](../D5/S3/Combinatorics/Graph/Domination/BresarHenningRallGrundyRefutation.lean) ·
[Preregistration](https://github.com/the-omega-institute/trureturing/issues/44867)

## Triage

The negative answer was already implicit in earlier incidence results.
For the affine graph, Vinh’s estimate bounds the rectangle product by
$p^3$. For the projective incidence graph, Theorem 3 of De Winter,
Schillewaert and Verstraete bounds it by $q(q-\sqrt q+1)^2$. The
projective graph has $2(q^2+q+1)$ vertices, degree $q+1$, and no
four-cycles. Applying the balanced prefix and suffix construction
gives a sublinear bound in both families. These are literature
implications via the sequence reduction.
[Vinh](../Library/FiniteGeometry/vinh2011finitefieldincidence.md) ·
[De Winter et al.](../Library/FiniteGeometry/dewinterschillewaertverstraete2012incidencefree.md)

## ASSUMED-UNVERIFIED

The bounded literature screen found no explicit answer to the
numbered question. Priority for the reduction to Question 1 and the
journal version’s question locator remain unverified.
[arXiv v1](https://arxiv.org/pdf/1601.07525v1#page=18) ·
[Preregistration](https://github.com/the-omega-institute/trureturing/issues/44867)
