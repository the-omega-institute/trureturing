---
slug: mojallal-2026-connected-fractional-zero-forcing-gap
bibkey: mojallal2026two
doi: null
url: https://arxiv.org/abs/2612.08785v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/GeneralizedPetersen/ZeroForcingThreeFinite.IsFort
  - D5/S3/Combinatorics/SpectralGraph/UnequalSpiderPowerZeroForcing.maxSymNullity
---

# Mojallal’s connected fractional zero forcing gap

## Problem

> Question 6.1. Is $Z^*(G)-M(G)$ unbounded among connected graphs?

For every real $L$, the question asks for a finite connected simple graph
$G$ with $L<Z^*(G)-M(G)$. Equation (2.1) minimizes the total of
nonnegative vertex weights that give each fort weight at least one. A fort
is a nonempty vertex set for which no outside vertex has exactly one
neighbor in the set. $M(G)$ maximizes the right-kernel dimension of
real symmetric matrices with arbitrary diagonal and exact off-diagonal
edge support. [Mojallal v1, Sections 2 and 6](https://arxiv.org/html/2612.08785v1)

## Motivation

The seventeen-vertex graph $D$ of Section 3 is the one-vertex sum of two
nine-vertex rooted branches. Its fort packing supplies a fractional weight
lower bound of $10/3$. Every allowed matrix on $D$ has rank at least
fourteen. [Mojallal v1, Propositions 3.3 and 3.7](https://arxiv.org/html/2612.08785v1#S3)

## Gap

Section 5 obtains unbounded separation with disconnected graphs.
The bounded-degree strengthening asks for a connecting construction that
preserves both the fort constraints and a positive gap per connector.
[Mojallal v1, Sections 5 and 6](https://arxiv.org/html/2612.08785v1#S5)

## Route

For $r>0$, join $r$ connectors in a path. Attach four disjoint copies of
$D$ to each connector by making it adjacent to every vertex in those copies.
The remaining edges are internal to each copy. The graph is connected and
has $69r$ vertices. A connector has $68$ copy neighbors and at most
two path neighbors. Every copy vertex has degree at most $18$.

In each copy, lift the four $U$ forts, the four $V$ forts and two
occurrences of the same root-and-b fort. The attached connector sees the
entire support of size at least two. Outside vertices in the same copy retain
their seed counts, and other vertices see zero. The incidence load is at most
three, so the ten inequalities force total weight at least $10/3$ in the
copy. With $4r$ copies and nonnegative connector weights, $Z^*(G)\ge 40r/3$.

In an allowed matrix, deleting the connector rows and columns leaves
$4r$ diagonal blocks. Each is an allowed matrix on $D$. Two branch
minors, chosen with interior rows and combined after transposing the first
by symmetry, give rank at least fourteen on $D$. Thus the full matrix
has rank at least $56r$ and $M(G)\le 13r$. The gap is at least $r/3$.
For a real $L$, choose a natural $n>3L$ and put $r=n+1$.

## Falsifier

An outside vertex seeing exactly one lifted fort vertex would invalidate the
fort-lifting step. A seed incidence load above three would invalidate the
counting step of this specific ten-support certificate. An allowed seed
matrix of rank below fourteen or a vertex of degree above seventy would
violate its stated bound.

## Evidence

For every real $L$, Lean gives one positive natural
$r$ for which $G_r=\mathrm{ConnectorPath}(r)$ is connected, has $69r$
vertices, has degree at most seventy at every vertex, and satisfies
$L<Z^*(G_r)-M(G_r)$. The endpoint is
`D5/S3/Combinatorics/Graph/Forts/MojallalQuestion61BoundedDegree.connected_bounded_degree_gap_unbounded`.

The vertex type of this graph is
$\mathrm{Fin}(r)\sqcup(\mathrm{Fin}(r)\times\mathrm{Fin}(4)\times\mathrm{Fin}(17))$.
Lean casts the natural value $M(G_r)$ to $\mathbb R$ before subtraction.

The declaration
`D5/S3/Combinatorics/Graph/Forts/MojallalQuestion61LPAttainment.fractionalZeroForcing_attained`
identifies Lean’s infimum with the source minimum. All-one weights are feasible, the closed
feasible sublevel at that cost lies inside the compact coordinate cube
$[0,|V|]^V$, and any feasible point outside the sublevel costs more.
For the nullity supremum, the allowed set contains the adjacency matrix
and its nullities are natural numbers bounded by the order, so the supremum
is an attained maximum.

The real fractional value and the natural nullity inside its real cast both
depend on the same $r$ from the endpoint. Four-slot registrations for the
supporting theorems remain pending.
[#41912](https://github.com/the-omega-institute/trureturing/issues/41912)

## Triage

Tier 1 source question. The bounded-degree result proves unboundedness on
one family of connected graphs with a uniform degree bound of seventy and a
gap lower bound of $|V(G_r)|/207$. Exact fractional and nullity values on
this family and the best uniform degree bound remain unresolved here.
[#41886](https://github.com/the-omega-institute/trureturing/issues/41886)

## ASSUMED-UNVERIFIED

The local #41886 record cites searches by arXiv identifier, paper title and
fractional zero forcing wording. Those searches found no independent
connected settlement in their stated scope. Publication priority and work
beyond that scope remain unverified.
