---
slug: manna-mandal-tura-2026-cograph-laplacian-cospectrality
bibkey: mannamandaltura2026cographcospectrality
doi: null
url: https://arxiv.org/pdf/2611.06981v1#page=23
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/SpectralGraph/NormalizedCographCotree.exists_cotree
---

# Laplacian-cospectral mates of unlabeled cographs

## Problem

Pallabi Manna, Santanu Mandal and Fernando C. Tura ask in the first sentence
of Open Problem 14.7 of *The Spectral Theory of Cographs: A Survey, Organized
by Graph Matrix*, arXiv:2611.06981v1, printed p. 23

> Do almost all cographs have a Laplacian-cospectral (equivalently, by Corollary 9.2(c), distance Laplacian-cospectral) mate?

[Published question](https://arxiv.org/pdf/2611.06981v1#page=23) ·
[Registered formulation](https://github.com/the-omega-institute/trureturing/issues/35187)

At each order, use the uniform distribution on isomorphism classes of finite
simple graphs with no induced four-vertex path. An exceptional class has no
distinct class in the same population with the same characteristic polynomial.
The ordinary Laplacian is the diagonal degree matrix minus adjacency.

| Source clause | Lean counterpart |
| --- | --- |
| Every sufficiently large order for each positive tolerance | For every real `ε > 0`, there exists a natural `N ≥ 2` and the strict cardinality bounds hold for every `n ≥ N` |
| All unlabeled cographs at a fixed order | `CographClass n` quotients the `IsP4Free` simple graphs on `Fin n` by graph isomorphism |
| Ordinary Laplacian-cospectral mate | `classLapCharpoly` descends `(G.lapMatrix ℤ).charpoly` to that quotient. `SingletonLapFiber` counts classes for which equality forces class equality |
| Connected ordinary and distance Laplacians | Both host and mate range over connected classes of order `n`. The distance Laplacian uses the native shortest-path matrix and its row sums |

## Motivation

A replacement confined to a whole subtree of a normalized cotree can supply a
mate within the cograph family. The connected case also gives the distance
Laplacian conclusion through the same-order equivalence in Corollary 9.2(c).
[Corollary 9.2(c)](https://arxiv.org/pdf/2611.06981v1#page=18)

## Gap

Wang and Huang prove asymptotic mate theorems for the generalized adjacency
and generalized signless Laplacian spectra. Their hierarchy avoidance
estimate applies once a suitable ordinary Laplacian pair is available. The
bounded literature screen recorded in the registration found finite ordinary
Laplacian constructions and no exact asymptotic settlement among the sources
examined. [Wang–Huang, §§3–5](https://arxiv.org/pdf/2507.16730v1) ·
[Search scope](https://github.com/the-omega-institute/trureturing/issues/35187)

## Route

The triangle disjoint from a three-leaf star and the three-vertex path
disjoint from a paw have the common polynomial
`X²(X − 1)²(X − 3)²(X − 4)`. The disjoint union product and the cone
identity give the equality over the integers. An isomorphism would map the
triangle into the three-vertex path by the component sizes, contradicting
adjacency.

Replace a whole occurrence of the first unsigned hierarchy with the second
at the same root operation. Disjoint union preserves the polynomial by the
block determinant product. Complementation reflects the action on the quotient by
constant vectors and gives preservation under join. At each ancestor,
cancelling the unchanged child isomorphism classes in the multiset of
children transports the nonisomorphism of the replaced child to the root.

At order at least two, each unsigned hierarchy has exactly one connected and
one disconnected realization. The fraction of singleton fibers in either
the connected or full population is bounded by the proportion of hierarchies
avoiding the designated seven-leaf hierarchy. The root multiset identities
give a strict radius gain for the avoidance series. A binary-root product
bound supplies an exponential lower bound for the total count at any point
between the two radii, where the weighted avoiding counts tend to zero.

## Falsifier

An infinite sequence of orders on which the ordinary Laplacian singleton
proportion stays above a fixed positive number would contradict the
assertion. The local construction requires the replacement to preserve the
ordinary Laplacian polynomial, remain a cograph of the same order and
connectivity, and change the graph isomorphism class.

## Evidence

`MannaMandalTuraLaplacianCospectrality.result` gives the three strict
cardinality bounds with a common threshold.
`CographHierarchyRadius.seven_leaf_singleton_proportions_tendsto_zero`
establishes the ordinary Laplacian bounds via the avoiding population.
`MannaMandalTuraLaplacianCospectrality.distanceLaplacian_charpoly_eq_iff`
identifies the two connected spectral comparisons by
`DL = 2nI − 2J − L` and reflection off the constant line.
[Corollary 9.2(c), printed p. 18](https://arxiv.org/pdf/2611.06981v1#page=18)

## Triage

### What the settlement shows

The exceptional proportions decay to zero for ordinary Laplacian
cospectrality on all unlabeled cographs and for both Laplacians on the
connected population. The argument uses a finite replaceable pair and a
bound on the size of the avoiding population. This bounds the density of
cographs determined by their ordinary Laplacian within the cograph population.
Identifying the individual classes determined by their L-, Q-, D- or
S-spectrum is the separate classification question in the second sentence of
Open Problem 14.7, outside the scope of these bounds.

## ASSUMED-UNVERIFIED

The literature screen in the registration did not obtain the final journal
texts of Wang–Huang and Barik–Reddy. Priority beyond the screened sources
remains unverified.
