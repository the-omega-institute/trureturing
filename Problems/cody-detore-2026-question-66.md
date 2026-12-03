---
slug: cody-detore-2026-question-66
bibkey: codydetore2026metricperfection
doi: null
url: https://arxiv.org/html/2601.04351v2
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/GeneralPosition/CodyDetoreQuestion66.result
---

# Cody–Detore Question 6.6 on (3,2)-perfect graphs

## Problem

Brent Cody and Rose Detore ask which graphs are $(3,2)$-perfect.
Definition 3.1 requires $\chi^3_2(H)=\lceil\omega^3_2(H)/2\rceil$ for
every induced subgraph $H$. Definition 1.1 computes both invariants using
shortest paths in $H$ of length at most two. [Question 6.6](https://arxiv.org/html/2601.04351v2#S6.Thmtheorem6), [Definition 3.1](https://arxiv.org/html/2601.04351v2#S3.Thmtheorem1), [Definition 1.1](https://arxiv.org/html/2601.04351v2#S1.Thmtheorem1).

| Source clause | Lean counterpart |
| --- | --- |
| Graph $G$ and each induced subgraph $H$ | `G : SimpleGraph V` on any vertex type, and `G.induce s` for every `s : Set V` |
| Bounded shortest paths in $H$ | Native geodesics of length at most two in `G.induce s` |
| $\omega^3_2(H)$ | Greatest attained size of a finite vertex set whose every three-element subset is contained in some bounded geodesic. Every clique in the source's set-based sense has at most four vertices. |
| $\chi^3_2(H)$ | Least admissible palette size. Each bounded geodesic contains fewer than three vertices of any one color. A graph with no finite palette has no such least count. |
| $\lceil\omega^3_2(H)/2\rceil$ | Natural division of $\omega+1$ by two in `PerfectionEquality` |
| The empty induced subgraph | The first equivalence tests nonempty $H$. The second admits a zero palette on empty $H$. The third proves that the literal positive-palette reading for every $H$ is impossible. |

## Motivation

The source gives trees and cycles as examples. Two-subcolorability gives a
criterion for arbitrary graphs, including infinite graphs. Both labels may
be used, and either may be absent. [Cody–Detore, §6](https://arxiv.org/html/2601.04351v2#S6), [Marin and Watrigant on subcoloring](https://drops.dagstuhl.de/storage/00lipics/lipics-vol345-mfcs2025/html/LIPIcs.MFCS.2025.74/LIPIcs.MFCS.2025.74.html).

## Gap

The classification connects the source's normalized clique equality on
every induced subgraph to the existence of a single two-label coloring.
Targeted searches for the authors, paper identifier, problem name, and
two-subcoloring equivalence found no prior exact classification in the
sources checked. The Mathesis snapshot has no matching entry in its works,
nodes, repository map, or either archive index. [Preregistration](https://github.com/the-omega-institute/trureturing/issues/36218), [Mathesis catalog](https://github.com/mathesis-papers/catalog/tree/9e7bd81fb6e9da3addb87a4f990478dc07b8226d).

## Route

A three-vertex set is contained in a geodesic of length at most two exactly
when it induces a three-vertex path. A $(3,2)$-clique on five vertices would
have exactly two edges on every triple. Given a nonedge, its ends would
both be adjacent to all three remaining vertices. Those three vertices
would then be pairwise nonadjacent, contradicting the triple requirement.
Thus the clique ceiling on a nonempty graph is one in the absence of such
a path and two in its presence.

A color class avoids induced three-vertex paths exactly when each of its
connected components is a clique. Such a coloring restricts to any induced
subgraph. Conversely, on a nonempty carrier, perfection applied to the
whole graph gives a palette of size at most two. The empty carrier admits
the empty coloring. Its clique number is zero and its least positive
palette is one.

## Falsifier

A graph for which either perfection equivalence fails would refute the
classification. A graph satisfying the literal positive-palette reading
on all induced subgraphs would refute the third clause. The Lean theorem
proves all three clauses for the same arbitrary graph.

## Evidence

The theorem `result` proves both equivalences and the impossibility
statement. Its Reg source records a dependent-family realization with the
nonemptiness readout on the induced vertex set. [Lean module](../D5/S3/Combinatorics/Graph/GeneralPosition/CodyDetoreQuestion66.lean), [Blueprint](../Blueprint/D5/S3/Combinatorics/Graph/GeneralPosition/CodyDetoreQuestion66.md), [Reg module](../Reg/D5/S3/Combinatorics/Graph/GeneralPosition/CodyDetoreQuestion66.lean), [Issue result](https://github.com/the-omega-institute/trureturing/issues/36218#issuecomment-7266126740).

## Triage

Under either the nonempty or zero-palette convention, the answer is
precisely the two-subcolorable graphs. Under the literal reading that
requires positive palettes even on the empty induced subgraph, the class
is empty.

## ASSUMED-UNVERIFIED

Literature priority beyond the sources checked remains unverified.
