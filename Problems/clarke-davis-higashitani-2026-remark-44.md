---
slug: clarke-davis-higashitani-2026-remark-44
bibkey: clarkedavishigashitani2026vertices
doi: 10.48550/arXiv.2612.13283
url: https://arxiv.org/html/2612.13283v1#S4.Thmthm4
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Poset/PreorderPolytope/VertexPosetBijection.vertexPoset_inverse
---

# Clarke–Davis–Higashitani Remark 4.4

## Problem

> A direct bijection between vertices of $Q_{\tau(n)}$ and $\Pi_n$ is currently unknown.

For each $n\ge 0$, the domain consists of the real extreme points of the
polytope on the coordinatewise product of the $n$-element and two-element
chains. The coordinates are nonnegative and their sum on each lower ideal
$I$ is at most $|I|$. The codomain consists of order-isomorphism classes of
finite posets with a least element and exactly two elements in each positive
rank through the maximum rank $n+1$. The rank of a point is the common
length of every saturated chain to it from the least element. Maximal elements
can occur at any positive rank. [arXiv:2612.13283v1, Definition 1.1](https://arxiv.org/html/2612.13283v1#S1.Thmthm1) ·
[Remark 4.4](https://arxiv.org/html/2612.13283v1#S4.Thmthm4)

## Motivation

Theorem 4.3 gives the generating function for the vertices, which also
counts the posets of Remark 4.4. A direct correspondence determines the
poset class from each vertex and the coordinates from each poset class.
[Theorem 4.3](https://arxiv.org/html/2612.13283v1#S4.Thmthm3) ·
[Tier 1 preregistration #42181](https://github.com/the-omega-institute/trureturing/issues/42181)

## Gap

Proposition 4.2 characterizes the vertices by canonical chains. The vertex
map must recover that chain from real coordinates. On the poset side, the
construction must give the same output under arbitrary choices of the
labels of each rank pair. The two encodings must then be connected by
inverse recodings at the same length.
[Proposition 4.2](https://arxiv.org/html/2612.13283v1#S4.Thmthm2)

## Route

Sum the normals of the inequalities tight at the vertex. Their objective
exposes that vertex. Sort its positive weights and take successive unions of
the corresponding principal ideals. Telescoping the prefix inequalities
proves optimality of the vector of cardinality increments. Strictly
decreasing positive weights on the chosen endpoints and negative weights
elsewhere expose the increment vector for any strict chain. Commuting an
adjacent lower-only step and upper-only step preserves the vector and gives
a canonical order. Its endpoint weights recover the canonical chain.

Use the column alphabet $B,U,L,X,D$ for a blank, upper endpoint, lower
endpoint, both endpoints, and diagonal step. Each $L$ must precede a later
$U$ or $X$ before the next $D$ or the end of the word.
Read a poset as consecutive-rank cover matrices. Normalize each matrix
under the swaps still allowed by the preceding layers. A symmetric top
pair can be swapped by an automorphism of the truncated order. At an
asymmetric pair its two labels are fixed by those layers.

From state $S$, digits $0,1,2$ give $B,U,X$. Digit $3$ starts a maximal
run of asymmetric digits $4,5$. An empty run gives $D$. A nonempty run
gives $L$, then $B$ or $L$ for each nonfinal digit and $U$ or $X$ for the
last digit. The first $U$ or $X$ after that opening $L$ identifies the
end of the run in the inverse. The remaining digits $0,1,2,3$ have the
same destination from either incoming state. Realizing the normalized
cover table or reconstructing the ideal increments completes the two maps.

## Falsifier

A collision, a missing real extreme point or poset, or a violation of one
of the two inverse laws would invalidate the claimed construction.

## Evidence

`vertexToPoset` and `posetToVertex` are the two maps of
`vertexPosetEquiv`. Their inverse laws are proved for all $n$ in
`D5/S3/Combinatorics/Poset/PreorderPolytope/VertexPosetBijection.vertexPoset_inverse`.
The quotient uses order isomorphisms of the underlying orders. The rank
functions and the labels chosen for rank pairs impose no extra condition
on an isomorphism. [Lean source](../D5/S3/Combinatorics/Poset/PreorderPolytope/VertexPosetBijection.lean)

## Triage

### What the settlement shows

The inverse laws give a direct correspondence for the two classes counted
in Remark 4.4. The strict greedy increments and the cover normalization
make the encodings invertible. At $n=0$ the sole vertex is the empty
vector, paired with the three-element poset with two covers of its least
element. Theorem 4.3 supplies the common count independently of the
correspondence. [Lean proof](../D5/S3/Combinatorics/Poset/PreorderPolytope/VertexPosetBijection.lean) ·
[Theorem 4.3](https://arxiv.org/html/2612.13283v1#S4.Thmthm3)

## ASSUMED-UNVERIFIED

Publication priority beyond the literature search recorded in the
preregistration is unverified. [#42181](https://github.com/the-omega-institute/trureturing/issues/42181)
