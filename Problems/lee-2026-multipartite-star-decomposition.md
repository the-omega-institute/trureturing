---
slug: lee-2026-multipartite-star-decomposition
bibkey: lee2026stardecomposition
doi: 10.48550/arXiv.2611.24973
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/StarDecompositions/LeeThreshold.leeQuestion6i
url: https://arxiv.org/html/2611.24973v1#S6
---

# Lee’s adjacent degree-sum threshold for star decompositions

## Problem

> Does $\sigma(G) \ge k^2$ guarantee a $\{K_{1,k},K_{1,k+1}\}$-decomposition for every complete multipartite graph when $k \ge 4$?

[Juho Lee, Question 6(i)](https://arxiv.org/html/2611.24973v1#S6)

In the formal statement, each edge $uv$ must satisfy $d(u)+d(v)\ge k^2$.
An equivalence between the star slots and the graph edges encodes an exact edge partition.
The formal statement quantifies over arbitrary finite vertex types. Edgeless graphs
have the empty decomposition.

## Motivation

The question asks for the exact degree-sum condition at the first integer above
Lee's obstruction. Proposition 4.6 attains $k^2-1$ with complete tripartite
part sizes $k(k-1)-1$, $k-2$, and $1$ for every $k\ge3$.
[Published sharpness example](https://arxiv.org/html/2611.24973v1#S4.Thmtheorem6)

## Gap

For every $k\ge4$, the proof of `LeeThreshold.leeQuestion6i` establishes
that $k^2$ suffices. Lee’s Proposition 4.6, formalized as
`Finite.sharpness_tripartite`, rules out every integer threshold $t\le k^2-1$
because its tripartite counterexample has $\sigma(G)=k^2-1$. Together these
give $k^2$ as the least sufficient integer threshold.
[Lee’s Proposition 4.6](https://arxiv.org/html/2611.24973v1#S4.Thmtheorem6)

## Route

Assign each edge to one of its endpoints. A star partition of the desired kind
exists exactly when each resulting outdegree is a nonnegative combination of
$k$ and $k+1$. A prescribed score vector with the correct total is feasible if
each induced vertex subset spans at most the sum of the scores on that subset.

Finite multipartite graphs can be put into a model with descending positive
part sizes. The proof uses strong induction on order and handles edgeless
graphs and two-part graphs directly. A parity argument applies to large
parts. For $k=4$, if the remaining branch has a counterexample, one of
minimum order has at most fifteen vertices. Let $\delta$ be the minimum
degree. For $k\ge5$, half-degree rounding covers $\delta\ge2k$. The large-part
and edgeless cases cover $\delta\le k$. For $k\ge9$, the cyclic construction
covers the remaining range $k+1\le\delta<2k$. In the remaining cases for
$5\le k\le8$ in this same degree range, and in the bounded-order case for
$k=4$, the part lists lie in finite domains where successful deletions or
checked scores supply decompositions.

## Falsifier

A finite complete multipartite graph with $k\ge4$, every adjacent degree-sum
at least $k^2$, and no partition of its edges into the two star sizes would
contradict the sufficiency theorem.

## Evidence

The Lean declarations `LeeThreshold.leeQuestion6i` and
`Finite.sharpness_tripartite` establish sufficiency and sharpness. The
finite proof checks 71, 78, 170, 347, and 666 score certificates at $k=4,5,6,7,8$,
respectively. The endpoint axiom closures consist of `propext`,
`Classical.choice`, and `Quot.sound`.
[Implementation issue](https://github.com/the-omega-institute/trureturing/issues/40018)

## Triage

- **Proved.** The two star sizes achieve an exact threshold of $k^2$ for every
  $k\ge4$ in complete multipartite graphs.
- **Proved.** The $k^2-1$ obstruction follows from the missing semigroup score
  $k(k-1)-1$. The forced edge directions around the first part leave the
  singleton with precisely that score.
- **Proved.** For every $k\ge4$, at threshold $k^2-1$ the minimum number of
  nonempty parts in a counterexample is three. Graphs with at most one
  nonempty part are edgeless, the bipartite theorem covers two nonempty
  parts, and Proposition 4.6 supplies a counterexample with three.

## ASSUMED-UNVERIFIED

Exhaustive literature coverage and priority remain unverified. The targeted
search recorded in #40018 found no published proof of the full sufficiency
claim. [Literature search scope](https://github.com/the-omega-institute/trureturing/issues/40018)
