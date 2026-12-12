---
slug: caro-zarb-2026-uniform-additive-conjecture
bibkey: carozarb2026spreads
doi: 10.48550/arXiv.2612.16300
url: https://arxiv.org/abs/2612.16300v1
triage: theorem
motivation_gids:
  - D5/S3/FiniteGroups/Hall/PrescribedDifferences.numbering_iff_sum_eq_zero
---

# Caro–Zarb's uniform additive conjecture for degree spreads

## Problem

The paragraph immediately after Problem 35 contains the conjecture.

> More strongly, we conjecture that $\operatorname{MT}(n,d,k)\leq\operatorname{MD}(n,d,k)+O(d)$ for all $(d,k)$ and sufficiently large $n$, with an absolute constant in the $O(d)$ term.

In the paper, $d\ge1$, $k\ge0$ and $n\ge d+1$ are integers. The
conjecture asks for an absolute $C$ such that for every $d,k$ in this
range the gap is at most $Cd$ at all sufficiently large orders.
[Additive conjecture](https://arxiv.org/html/2612.16300v1#S6.p4.1)

`CaroZarb.mt_le_md_add` states
$\operatorname{MT}(n,d,k)\le\operatorname{MD}(n,d,k)+\max\{2d-1,0\}$
for all natural $n,d,k$. The maximum expresses Lean's natural-number
subtraction. When $n<d$, the $d$-tree class is empty and the natural
infimum of the empty set is zero, so $\operatorname{MT}(n,d,k)=0$.
For the published conjecture, $C=2$ suffices at every order $n\ge d+1$.

## Motivation

The $k$-spread of a finite simple undirected graph is the maximum number
of vertices with degrees in $[a,a+k]$, for integer $a\ge0$. Both endpoints
count. In particular $k=0$ tests a single degree. For $d\le n$,
$\operatorname{MD}$ is the minimum over $n$-vertex edge-maximal
$d$-degenerate graphs. Every
nonempty subgraph has a vertex of degree at most $d$, and a missing
edge cannot be added on the same vertex set while preserving that
property. In the same range, $\operatorname{MT}$ is the minimum over
$n$-vertex $d$-trees, built from $K_d$ by attaching each new vertex to
exactly an existing $d$-clique. The separate theorem `CaroZarb.md_le_mt` gives
$\operatorname{MD}(n,d,k)\le\operatorname{MT}(n,d,k)$ for natural
$d\le n$ and $k$ by inclusion of the graph classes.
[Definitions in §1](https://arxiv.org/html/2612.16300v1#S1) ·
[Lemma 5](https://arxiv.org/html/2612.16300v1#Thmtheorem5) ·
[$d$-tree definition](https://arxiv.org/html/2612.16300v1#S2.SS2.p4.1)

## Gap

Theorem 31 gives the bound $2d$ at every legal order for $k\ge d-1$.
The conjecture asks for an absolute constant across all widths and all
positive $d$. The bounded literature search found no earlier exact
settlement of that full assertion.
[Theorem 31](https://arxiv.org/html/2612.16300v1#Thmtheorem31) ·
[Literature note](../Library/Analysis/carozarb2026spreads.md#literature-search) ·
[Issue #43542](https://github.com/the-omega-institute/trureturing/issues/43542)

## Route

For $0<d<n$, use the following construction.

1. Choose a maximal $d$-degenerate minimizer and put $L=n-d>0$. A
   saturated construction order has an initial $K_d$ followed by $L$
   vertices with exactly $d$ earlier neighbors. There are
   $dn-\binom{d+1}{2}$ edges. Every degree is at least $d$ and the
   handshake lemma gives total degree excess
   $\sum_v(\deg(v)-d)=d(L-1)$. Discard the initial $d$ labels and give
   each other label duration $\deg(v)-d$. Add the shortfall to $dL$ to
   the final original label, which has degree $d$ and original duration
   zero. The shortfall is at least $d$.
   [Lemma 5](https://arxiv.org/html/2612.16300v1#Thmtheorem5)
2. Apply Hall's prescribed-difference theorem on $\mathbb Z/L\mathbb Z$
   to the labelled durations, whose sum is zero modulo $L$. Translate
   the numbering to put the adjusted label at position $L-1$. For the
   reordered duration $\ell_i$, the residues of $i+\ell_i$ permute
   $0,\ldots,L-1$. Writing $i+\ell_i=Lq_i+r_i$ and summing cancels the
   position and residue sums, yielding $\sum_i q_i=d$. At most $d$
   endpoints therefore wrap past the last step.
   [Hall's Lean theorem](https://github.com/the-omega-institute/trureturing/blob/dev/D5/S3/FiniteGroups/Hall/PrescribedDifferences.lean#L190)
3. Start with $d$ active clique vertices. At each step attach the new
   vertex to the active clique, then retire the arrival assigned to
   that endpoint, or a distinct initial vertex if the endpoint wraps.
   The permuted residues assign one retirement to each step. The
   $d$ remaining vertices form a clique because they are a subset of
   the clique formed by the new vertex and its earlier neighbors.
   For an arrival at $i$, its later neighbors are exactly the arrivals
   at steps $j$ with $i<j\le i+\ell_i$ and $j<L$. A zero duration
   allows retirement at the arrival step, after its edges are added.
4. Each unwrapped arrival has its original degree under the label
   permutation. The adjusted last arrival also has its original degree
   $d$ because it has no later neighbors. Its positive duration makes
   it one of the wrapped arrivals. Only the $d$ initial vertices
   and at most $d-1$ other wrapped arrivals remain unmatched.
   The matched vertices inject into the original degree window with
   the same endpoints. Maximizing over windows proves the upper bound.

At $n<d$, the upper bound follows from the zero infimum and
nonnegativity. At $n=d$, the complete graph is the unique edge-maximal
graph and is a $d$-tree. At $d=0$, the edgeless graph is the unique graph in
each class. All its vertices have degree zero, so both optima equal
$n$ and the additive term is zero.

## Falsifier

A counterexample to the Lean upper bound would be a triple of natural
numbers satisfying
$\operatorname{MT}(n,d,k)>\operatorname{MD}(n,d,k)+\max\{2d-1,0\}$.
The construction includes zero durations and $L=1$. At $L=1$,
both classes consist of the complete graph $K_{d+1}$ and the gap is
zero. At $d=1$ and $n\ge 1$, both classes consist of trees and the gap is
also zero. At $n=0$, both spreads are zero. The edge-maximal class contains
only the empty graph, and the $d$-tree class is empty if $d=1$.
The two-sided comparison needs the order restriction with these
definitions. At $(n,d)=(1,2)$ the $d$-tree class is empty and Lean's
natural infimum gives $\operatorname{MT}=0$, while $\operatorname{MD}=1$
for every $k$.

## Evidence

The upper bound `CaroZarb.mt_le_md_add` is unconditional. The separate
lower bound `CaroZarb.md_le_mt` and the two-sided comparison use $d\le n$.
The Lean graph definitions use `SimpleGraph (Fin n)`, degree in induced
subgraphs for degeneracy, strict graph supergraphs on the same carrier
for edge-maximality, and a saturated order with clique back-neighborhoods
for $d$-trees.
Degree windows use both inequalities `a ≤ degree` and
`degree ≤ a + k`. Both graph-class infima are attained when $d\le n$.
The upper bound has declaration GID
`D5/S3/Combinatorics/Graph/DegreeSpread/CaroZarb.mt_le_md_add`.
[Lean owner](../D5/S3/Combinatorics/Graph/DegreeSpread/CaroZarb.lean) ·
[Issue #43542](https://github.com/the-omega-institute/trureturing/issues/43542)

## Triage

Tier 1 external conjecture. The comparison gives the absolute
constant $2$ at every order in the published range. In the scheduling
construction the degree matching works for all widths with the same
exceptional set. The finite bound also controls the normalized gap
used in the common-limit proof.
[Problem 35 dossier](caro-zarb-2026-problem-35.md)

## ASSUMED-UNVERIFIED

The optimal uniform constant and publication priority remain
unverified by this comparison and the bounded literature search.
[Literature search](../Library/Analysis/carozarb2026spreads.md#literature-search)
