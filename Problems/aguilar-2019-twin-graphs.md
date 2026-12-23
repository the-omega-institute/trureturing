---
slug: aguilar-2019-twin-graphs
bibkey: aguilar2020strongly
doi: 10.1109/TCNS.2019.2951665
url: https://arxiv.org/abs/1911.06398v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/SpectralGraph/AguilarTwinGraph.aguilar_twin_graph_exists
---

# Aguilar's twin graph conjecture

## Problem

Section III of arXiv:1911.06398v1, immediately after Definition III.1, asks:

> We conjecture that twin graphs exists for all n ≥ 7.

A twin pair consists of distinct vertices u and v such that
\(N(u)\setminus\{v\}=N(v)\setminus\{u\}\). A twin graph has simple
Laplacian spectrum and the maximum number \(\lfloor(n-1)/2\rfloor\) of
twin pairs. The Laplacian is the degree matrix minus the adjacency
matrix. Simple spectrum means algebraic multiplicity one for each
eigenvalue. [Definition III.1](https://arxiv.org/html/1911.06398v1#S3.Thmdefinition1) ·
[Conjecture](https://arxiv.org/html/1911.06398v1#S3.p8.1)

## Motivation

The paper reports numerical witnesses at orders 7 through 10. The
conjecture asks for one witness at each order in an unbounded range.
Its twin condition includes adjacent pairs and nonadjacent pairs.
[Preregistration #38623](https://github.com/the-omega-institute/trureturing/issues/38623)

## Gap

The cited literature screen found no resolution. The antiregular
spectrum and the Laplacian join rule supply ingredients. The twin-difference
eigenvalues and the quotient eigenvalues of the doubled graph must be distinct
within each part and across the two parts. [Preregistration #38623](https://github.com/the-omega-institute/trureturing/issues/38623) ·
[Theorem V.1](https://arxiv.org/html/1911.06398v1#S5.Thmtheorem1)

## Route

For base order \(k\ge3\), double a rooted connected antiregular graph.
Replace every base edge by all four edges between its two vertex pairs.
Add a vertex adjacent to the root pair. Add an edge inside each nonroot
pair of base degree at least \(\lceil k/2\rceil\). Pair differences give
distinct labels. Pair-constant vectors give a quotient similar to a
rank-one update of \(\operatorname{diag}(2L_H,0)\). Every nonzero
base eigenvector has nonzero root coordinate. The rank-one analysis
excludes positive doubled base eigenvalues from the quotient. The
quotient characteristic polynomial at the root-pair label is 2 modulo
4, excluding the remaining collision.

The odd graph has connected complement because the base root has a
nonneighbor. Coning the odd graph gives the next even order. The old
nonzero Laplacian eigenvalues shift by one, and connectedness of the
old complement prevents a collision with the new order. The cone
preserves the twin pairs and its new universal vertex has no twin.

## Falsifier

An order \(n\ge7\) with zero twin graphs would refute the conjecture. For
the construction, a repeated root of its Laplacian characteristic
polynomial, a failed twin relation, or a wrong number of disjoint pairs
would invalidate the proposed witness at that order.

## Evidence

The result uses graphs on \(\operatorname{Fin}(n)\) and certifies
connectedness, splitting and distinct real characteristic roots, and
a pairwise disjoint family of size \(\lfloor(n-1)/2\rfloor\). It also
bounds every disjoint twin family in the same witness by that size.
In a simple-spectrum graph two distinct twin pairs cannot share a
vertex. Two overlapping pairs would give linearly independent
Faria eigenvectors at the same eigenvalue. Thus the witness realizes
the count of unordered twin pairs in Definition III.1.
[Section III](https://arxiv.org/html/1911.06398v1#S3)

## Triage

The construction supplies all odd orders from 7 and all even orders
from 8. The connected witnesses have simple zero eigenvalue, and
in general the multiplicity of zero in a real Laplacian equals the
number of connected components. The modulo-four obstruction provides
an integer test for separating the single odd pair eigenvalue from
the quotient.

## ASSUMED-UNVERIFIED

Literature priority beyond the preregistration's screened scope is
unverified. Strong uncontrollability is the distinct property in
Definition IV.1. The counts below the conjecture's range and the
enumerated values of \(w(n)\) are outside this settlement.
[Definition IV.1](https://arxiv.org/html/1911.06398v1#S4.Thmdefinition1)
