---
slug: cosme-alvarez-zenteno-2026-cyclic-cubic-domination-factor
bibkey: cosmealvarezzenteno2026dominationgalois
doi: 10.48550/arXiv.2611.37797
url: https://arxiv.org/abs/2611.37797v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Domination/CyclicCubicFactor.cyclic_cubic_factor_of_connected_nine_vertex_graph
---

# A cyclic cubic factor of a domination polynomial

## Problem

At the start of the proof of Proposition 6.3, José Luis Cosme-Álvarez and
Adrián Zenteno write:

> In degree three, $S_3$ occurs for $K_{1,3}$, while $\mathbb Z/3\mathbb Z$ remains open.

Does there exist a finite connected simple graph $G$ whose domination
polynomial has a monic irreducible cubic factor over $\mathbb Q$ with cyclic
Galois group of order three? The domination polynomial is
$D(G,X)=\sum_{S\text{ dominates }G}X^{|S|}$. The Galois group is that of the factor's
splitting field over $\mathbb Q$.
[Opening of the proof of Proposition 6.3](https://arxiv.org/html/2611.37797v1#S6.p8.1)
[Verified source locator](../Library/Zeros/cosmealvarezzenteno2026dominationgalois.md)

## Motivation

The cubic case distinguishes the two transitive groups on three roots.
The source realizes the symmetric group on three roots with the
three-leaf star. Realizing the cyclic group completes the cubic factor case.

## Gap

The question concerns the degree and splitting field of one irreducible
factor of an ordinary domination polynomial of a connected graph.
The versioned paper identifies the cyclic cubic case as open.
[Preregistered scope and literature search](https://github.com/the-omega-institute/trureturing/issues/36422)

## Route

Take the graph on vertices $0,\ldots,8$ with undirected edges
$(0,5),(0,6),(0,7),(1,6),(1,7),(1,8),(2,7),(3,8),(4,8),(5,7),(5,8),(6,8)$.
Paths from $0$ reach every vertex. Partition the dominating sets according to
which support vertices among $7$ and $8$ they contain. An absent support
forces its leaves into the set, and a present support leaves their membership
free. Writing $t=1+X$, independent selections in the resulting blocks give
$X^2t^7$, $X^3t^2(t^3-1)$, $X^2t^3(t^3-1)$, and $X^3(t^2-1)^2$ for the
four cases. A nonempty selection from a block of size $k$ contributes
$t^k-1$. Adding and factoring gives
$$D(G,X)=(X^3+5X^2+6X+1)(X^2+4X^3+7X^4+4X^5+X^6).$$

Write $g=X^3+5X^2+6X+1$. The rational-root test limits a rational
root to $1$ or $-1$, where the values are $13$ and $-1$. Thus $g$ is
irreducible. If $r$ is the adjoined root, expanding the product of the
three linear factors for $r$, $-(r+2)^2$ and $r^2+3r-1$ recovers $g$.
The root field is a splitting field of degree three. Separability and
the prime-order group theorem give cyclicity.

## Falsifier

A vertex unreachable from $0$, a different dominating-set coefficient,
a nonzero remainder on division by $g$, a rational root of $g$, or
failure of the three linear factors to multiply to $g$ in its root field
would invalidate the corresponding step of the construction.

## Evidence

The Lean theorem gives a graph on Fin 9 and a rational polynomial with
connectivity, monicity, natural degree three, irreducibility, divisibility
of the graph's integer domination polynomial mapped to the rationals,
and a cyclic splitting-field Galois group of cardinality three.
Its statement ID is
sha256:acea18d76c26da5b888b389ca52d4ac81b3fe4b7f05d461e210b89e398864a8f.
[Lean proof](../D5/S3/Combinatorics/Graph/Domination/CyclicCubicFactor.lean)

## Triage

Proved.

### What the settlement shows

The four support cases give the exact factorization for a connected
nine-vertex graph. Its cyclic cubic factor completes the degree-three
factor-realization case alongside the source's three-leaf star. The
whole-polynomial realization of the cyclic group of order three in
Section 5, Question 4, remains unresolved here.
[Section 5](https://arxiv.org/html/2611.37797v1#S5)

## ASSUMED-UNVERIFIED

Priority beyond the literature searched for the preregistration remains
unverified. Forward-citation coverage is incomplete.
[Search scope](https://github.com/the-omega-institute/trureturing/issues/36422)
