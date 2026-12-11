---
bibkey: trureturing2026triplecupbound
authors: Trureturing contributors
year: 2026
title: The sharp fifteen-vertex bound for a nonzero rational triple cup product
doi: null
url: https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7627210004
claim: A finite simplicial complex with a nonzero product of three rational degree-one cohomology classes has at least fifteen vertices, and the bound is sharp.
strata_touched: []
license: citation-only
triage: anchor
---

# The sharp fifteen-vertex bound for a nonzero rational triple cup product

If $K$ is a finite simplicial complex and $a,b,c\in H^1(K;\mathbb Q)$ satisfy $a\smile b\smile c\ne 0$, then $K$ has at least fifteen vertices. The fifteen-vertex triangulation of the three-torus constructed by Kühnel and Lassmann attains the bound. This strengthens the $d=3$ torus-ring bound by requiring only one nonzero triple product. [Proof and replay source](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7627210004) · [Lee–Lim–Nevo, Theorem A and Conjecture 4.1](https://arxiv.org/html/2611.15358v1)

The fourteen-vertex lower bound leaves the endpoint of exactly fourteen labels. The graph-preserving reduction gives a pure support of a signed rational detecting 3-cycle with edge links of girth at least five. Its graph has minimum degree twelve. The detecting classes restrict with rank at least two on every six-set and rank three on every seven-set. Every supported triangle has two, three or four tetrahedral cofaces. [Earlier reduction and degree bound](../HomologicalAlgebra/trureturing2026triplecupminimumdegree.md)

## Branching triangles

An incidence-four face must be the sole branching face of each tetrahedron that contains it. If a second face branched, counting distinct neighbors in the six edge links would force at least 35 exterior incidences. The six-label rank condition allows at most one connected exterior trace on the tetrahedron and therefore at most 33 incidences. The local Boolean instances for an incidence-four edge in a vertex link of order 12 or 13 are both unsatisfiable. Their proofs reach the empty clause after 5,321 and 8,742 checked reverse unit propagation additions.

Once incidence four is gone, the existing incidence-three exterior completion certificates apply. Their inputs are the edge-link girth, the local branching bound and boundary rank bounds from six- and seven-label restrictions of the detecting classes. The replay checked 182,368 binary boundary rank clauses and 48,771 reverse unit propagation additions across the two link orders. [Incidence-three certificate and proof](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7419516504)

## Two cofaces per triangle

Gluing tetrahedra across paired triangle faces gives normalized vertex links that are closed orientable simplicial surfaces. The projected link rigidity and exterior completion theorems give one lifted vertex per original label and positive genus at every vertex. Let $s$ count original edges with two lifts, let $G$ be the sum of the fourteen link genera and set $L=s+G-14$. For $E$ edges and $T$ triangles in the original support, the Euler counts of the normalized links give $T=2(E+L)$.

The seven-label finite inequality $T_W\le E_W-1$ follows from $b_1(W)\ge3$ and $b_1(W-v)\ge 2$ for every label $v$ of $W$. Summing gives $5L\le E-26$. At $L=13$ equality forces every seven-set to have twenty triangles. Summation over the seven-sets of any ten labels would then give $35T_{10}=2400$, which is impossible. Thus $L\le12$.

The pure torus link catalogue gives $L\ge7$ and then leaves at most one torus link with no split incident edge. The one-repeat torus link catalogue leaves at most one genus-one link with exactly one split incident edge. Each of the other at least thirteen vertices either contributes an extra genus or uses at least two incidences of split edges, with at most one single-incidence exception. Thus $13\le L+1/2$ and $L\ge13$, a contradiction. The arguments use the local restrictions and the Euler counts on the normalized links. No equality involving the first or second Betti number of $K$ is needed. [Incidence-two transfer and catalogue references](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7627210004)

The proof uses exact finite computations. Lean formalization of the universal bound is recorded as follow-up work in [Requests #1120](https://github.com/the-omega-institute/trureturing-requests/issues/1120).
