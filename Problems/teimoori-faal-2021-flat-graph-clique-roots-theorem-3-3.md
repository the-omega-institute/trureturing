---
slug: teimoori-faal-2021-flat-graph-clique-roots-theorem-3-3
bibkey: teimoorifaal2021flat
doi: 10.48550/arXiv.2112.09721
url: https://arxiv.org/abs/2112.09721v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/CliquePolynomial/TeimooriFaalFlatCliqueRoots
---

# Two glued octahedra refute the flat-graph clique-root theorem

## Problem

Theorem 3.3 on page 5 of H. Teimoori Faal's *On Clique Roots of Flat Graphs* states,
“Let G be a K₄-free flat graph. Then, the graph G has only clique roots.”
Question 4.1 on page 6 asks, “Can we give an algorithmic proof of Theorem 3.3?”
Definition 2.2 defines flatness as at most two triangles through every edge.
Equation (1) and Definition 2.1 count cliques by size with one empty clique.
The paper calls the real zeros of the resulting polynomial clique roots.
The theorem ranges over finite simple undirected graphs and permits
disconnected graphs.
[Versioned source](https://arxiv.org/pdf/2112.09721v1)

## Motivation

The flatness condition bounds the degrees in every induced vertex neighborhood.
It permits more than one cycle component in a neighborhood, as at the shared
vertex of two glued octahedra. The partition in the paper's proof of Theorem
3.3 omits that neighborhood. The frozen module cited above supplies the
clique polynomial and flatness definitions used to formalize this statement.

## Gap

The claim requires every complex zero of the ordinary clique polynomial to
have imaginary part zero whenever `SimpleGraph.CliqueFree 4` and `IsFlat`
hold. The separate Conjecture 1 witness from the same paper contains
four-vertex cliques. The seven-vertex witness for Conjecture 4.1 in
*Sums of Polynomials and Clique Roots* has an edge in three triangles.
[Conjecture 1 dossier](teimoori-faal-2021-flat-graph-clique-roots-conjecture-1.md) · [Conjecture 4.1 dossier](tf2112.md)

## Route

Join two copies of the complete tripartite graph $K_{2,2,2}$ at vertex $0$.
The first copy has parts $\{0,1\},\{2,3\},\{4,5\}$ and the second has parts
$\{0,6\},\{7,8\},\{9,10\}$. A walk through both copies gives connectedness.
Finite kernel decisions check the absence of four-vertex cliques, the two
common neighbors of every adjacent pair, and the clique counts $1,11,24,16$.
Every higher coefficient vanishes because the graph is $K_4$-free. Each
octahedron contributes $(1+2x)^3$, as one can choose zero or one vertex
from each of its three parts. The empty clique and the singleton at $0$
were counted in both copies, giving $2(1+2x)^3-(1+x)$.

The resulting polynomial $1+11X+24X^2+16X^3$ has discriminant $-1664$.
A real splitting would make the discriminant a square by
`Cubic.discr_eq_prod_three_roots`. Algebraic closure of $\mathbb C$ supplies
the splitting over $\mathbb C$, and at least one zero has nonzero imaginary part.

## Falsifier

The glued graph satisfies both hypotheses of Theorem 3.3 and has a nonreal
zero of its ordinary clique polynomial.

The following smaller graphs are flat and $K_4$-free by construction. In
each case the displayed coefficients give a negative cubic discriminant.

| Graph | Vertices | Edge condition and connectedness | Clique polynomial | Discriminant |
| --- | ---: | --- | --- | ---: |
| Triangle and an isolated vertex | 4 | Disconnected. Every edge lies in one triangle. | $1+4x+3x^2+x^3$ | $-31$ |
| Two disjoint triangles | 6 | Disconnected with no isolated vertices. Every edge lies in one triangle. | $1+6x+6x^2+2x^3$ | $-108$ |
| Octahedron with a pendant edge | 7 | Connected. The pendant edge lies in zero triangles, and every octahedron edge lies in two. | $1+7x+13x^2+8x^3$ | $-107$ |
| Octahedron and triangle sharing a vertex | 8 | Connected. Each triangle edge lies in one triangle, and every octahedron edge lies in two. | $1+8x+15x^2+9x^3$ | $-279$ |

For the disconnected graphs, sum the clique polynomials and subtract one
duplicate empty clique. For the connected graphs, add the clique polynomial
of the pendant $K_2$ or the $K_3$ to $(1+2x)^3$ and subtract $1+x$ for the
cliques in the shared vertex.

## Evidence

The Lean module proves the negation of the universal claim with
`result`. Its private `gluedCertificate` proves connectedness, $K_4$-freeness,
the edge triangle counts, the clique polynomial, and the existence of a
nonreal zero on the eleven-vertex graph. A separate Lean replay checked
the same graph and its three simple roots. The smaller examples above use
direct clique counts and discriminant calculations.
[Lean source](../D5/S3/Combinatorics/Graph/CliquePolynomial/TeimooriFaalFlatTheoremRefutation.lean)

Hossein Teimoori Faal posed the question. The GPT Pro search identified the
glued-octahedron witness before the implementation was preregistered. The
primary-source audit identified the four- and six-vertex examples in the
literal domain. The independent check gave the seven- and eight-vertex
examples and verified the eleven-vertex witness separately.
[#37076](https://github.com/the-omega-institute/trureturing/issues/37076)

## Triage

### What the settlement shows

Theorem 3.3 is false even for connected graphs whose edges all lie in exactly
two triangles. Thus the assertion in Question 4.1 has no sound algorithmic
proof as stated. The graph also satisfies the edge hypotheses of Theorems
3.1 and 3.2, since it has no edge in zero triangles. The nonreal pair and
$C(G,-1)=-2$ refute their real-rootedness and root-at-$-1$ claims by the
same polynomial. These two consequences use the source statements and the
clique polynomial directly.
[Theorems 3.1–3.3](https://arxiv.org/pdf/2112.09721v1#page=4)

Exact enumeration outside Lean found minimum orders four for the literal
statement and seven with connectedness, scanning all labeled graphs through
order seven. The graph catalogue scan through order nine gives minimum
order eight with connectedness and no isolated edges, conditional on the
catalogue's completeness. The catalogue scan found zero 2-connected
counterexamples through order nine. The connected examples above have a cut
vertex, and the 2-connected subclass and the classification in Question 4.2
remain open here.
[Graph catalogue](https://users.cecs.anu.edu.au/~bdm/data/graphs.html)

## ASSUMED-UNVERIFIED

The literature and forum searches were bounded. Priority for these
counterexamples remains unverified.
