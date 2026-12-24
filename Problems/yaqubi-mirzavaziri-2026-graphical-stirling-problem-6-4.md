---
slug: yaqubi-mirzavaziri-2026-graphical-stirling-problem-6-4
bibkey: yaqubi2026graphicalstirling
doi: 10.48550/arXiv.2602.02046
url: https://arxiv.org/abs/2602.02046v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/GraphicalStirling/YaqubiMirzavaziriV1.problem_6_4
---

# Equality of marked and ordinary graphical Stirling counts

## Problem

Yaqubi and Mirzavaziri's Problem 6.4 asks which graphs on $n$ labeled
vertices have equal ordinary and marked graphical Stirling numbers of
the first kind for every $k$ in the declared range $1\leq r\leq k\leq n$,
with the first $r$ vertices marked.
[arXiv v1, Definition 4.1 and Problem 6.4](https://arxiv.org/abs/2602.02046v1) · [#43958](https://github.com/the-omega-institute/trureturing/issues/43958)

## Motivation

The marked count retains the cycle partitions in which all marked labels
belong to distinct blocks. Graph edges constrain the successor choices on
each block. Each supported cyclic order contributes one choice, so an
underlying set partition can contribute with multiplicity.
The factor $(m-1)!$ counts all cyclic orders on an $m$-element block
before the graph condition restricts the choices.

## Gap

The definitions express equality as a condition on all counted partitions.
The question asks for a condition on the graph that determines equality
throughout the specified range of block counts.

## Route

For a supported permutation, take the orbits and keep the successor at
each vertex. A singleton represents a fixed point and needs no edge.
A two-element orbit has one cyclic order and requires the edge between
its vertices. For any longer orbit the specified successive edges,
including the closing edge, must belong to the graph. Cyclic rotations
represent one order, and reversal gives a distinct order. Conversely the
successors of the chosen orders on the disjoint blocks form a supported
permutation. The inverse maps preserve block counts and mark separation.

At fixed $k$, two finite counts agree exactly when the mark-separation
filter retains every supported permutation with $k$ cycles. If a
permutation with $k$ cycles fails this filter, a nontrivial cycle of
length $\ell$ contains two marks. The other $k-1$ cycles require at least
$k-1$ vertices, giving $\ell+k-1\leq n$. For $k\geq r$ this implies
$\ell\leq n-r+1$. Conversely, any such short supported cycle through two
marks, with every other vertex fixed, fails the filter at
$k=n-\ell+1\in[r,n]$.

## Falsifier

To disprove equality throughout the range, exhibit a supported cycle
of length at most $n-r+1$ through two distinct marks. Fixing all vertices
outside that cycle gives a counted ordinary permutation that is absent
from the marked count at $k=n-\ell+1$.

## Evidence

The Lean declaration uses an arbitrary marked set $R\subseteq\mathrm{Fin}(n)$
and assumes $1\leq |R|$. Taking $R$ to be the vertices with values below
$r$ recovers the first $r$ labels. Its forward implication constructs a
supported permutation by fixing vertices off the given cycle. Its reverse
implication extracts the cycle of two marks that violate separation and
applies the bound from the sizes of all its remaining cycles.
[Lean theorem](../D5/S3/Combinatorics/Graph/GraphicalStirling/YaqubiMirzavaziriV1.lean)

### Draft v1 and literature search

The title page of draft v1 reads *On the Graphical r-Stirling Numbers of
the First Kind for Specific Graph Families*. Problem 6.4 reads
“Characterize the graphs $G$ for which
$\left[\begin{smallmatrix}G\\k\end{smallmatrix}\right]_r =
\left[\begin{smallmatrix}G\\k\end{smallmatrix}\right]$ for all $k$.”
Definition 4.1 specifies the range $1\leq r\leq k\leq n$ for that count.
[Title page](https://arxiv.org/pdf/2602.02046v1#page=1) · [Problem 6.4](https://arxiv.org/pdf/2602.02046v1#page=24) · [Definition 4.1](https://arxiv.org/pdf/2602.02046v1#page=11)

The recorded search covered the paper and its bibliography, project
issues and pull requests, and web queries for the title and exact
problem statement. It found a MathDB criterion based on a cycle
partition that violates mark separation at a fixed block count. The
screened sources yielded no exact bounded-cycle characterization for
Problem 6.4.
[MathDB record](https://mathdb.com/api/posts/06c8242a-f1a1-4ed0-9095-a084710856b9)

## Triage

### What the settlement shows

The graph satisfies the equality for all permitted $k$ exactly when
every supported cycle of length from $2$ through $n-r+1$ contains at
most one mark. The same theorem works for any choice of $r$ marked
vertices. The bound comes from the maximal number $n-\ell+1$ of
blocks that can coexist with a specified cycle of length $\ell$, achieved
by singleton blocks on the remaining vertices. This answers Problem 6.4
for the stated range by
`D5/S3/Combinatorics/Graph/GraphicalStirling/YaqubiMirzavaziriV1.problem_6_4`.

The equality quantified by the theorem runs over the full interval of
permitted block counts. The obstruction constructs a failure at a
specific count in that interval.

## ASSUMED-UNVERIFIED

The recorded search found one citing work listed in OpenAlex. The
citing-list request returned HTTP 429, leaving that work unidentified
and unread.
[OpenAlex record](https://openalex.org/W7127374912)
