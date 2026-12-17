---
slug: yan-xie-huang-xu-2026-problem-5-2
bibkey: yanxiehuangxu2026median
doi: 10.48550/arXiv.2612.06800
url: https://arxiv.org/abs/2612.06800v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Distances/MedicoConvexSubgraph
  - D5/S3/Combinatorics/Graph/Distances/MedicoPartialCube
---

# Yan, Xie, Huang and Xu’s Problem 5.2

## Problem

> Does every non-median $K_{2,4}$-free $k$-median graph contain a convex $Q_{3}^{-}$ or a convex $K_{2,3}$?

[Problem 5.2](https://arxiv.org/html/2612.06800v1#S5.Thmtheorem2)

The paper ranges over finite simple undirected graphs and
$1\le k\le |V(G)|$. A $k$-median graph has at least $k$ medico vertices.
A vertex $\mu$ is medico when $I_G(\mu,u)\cap I_G(\mu,v)\cap I_G(u,v)$
contains exactly one vertex for every pair $u,v$. A graph is median
when every vertex is medico. For a finite graph, a medico vertex and a
non-medico vertex thus express the non-median $k$-median hypothesis
for some $k\ge 1$.

Every pair $u,v$ in a graph with a medico vertex in the paper's sense has a nonempty
interval $I_G(u,v)$, since their rooted median belongs to it. This
gives the connectedness used in Lean. In a connected graph
$I_G(x,x)=\{x\}$, and a repeated vertex belongs to the other two
intervals, so repeated entries always have that vertex as their unique
median. The Lean predicate can therefore quantify over pairwise
distinct triples. In the connected graph, its distance-addition
equalities express the same shortest-path intervals.

The paper's $K_{2,4}$ exclusion is induced. A convex subgraph is induced
on a vertex set containing $I_G(u,v)$ for every pair of its vertices.
Lean expresses this by containment of every ambient shortest walk in
the induced image. Shortest walks are paths, since deleting a repeated
section would shorten a walk. The paper defines $Q_3^-$ by deleting
one cube vertex and illustrates deletion of $111$. Lean deletes $000$.
A coordinate flip on each bit where two deleted vertices differ
preserves adjacency and identifies the corresponding punctured cubes.
[Medico and median definitions in §1](https://arxiv.org/html/2612.06800v1#S1) · [Graph conventions and convexity in §2](https://arxiv.org/html/2612.06800v1#S2)

## Motivation

The paper's Theorem 1.2 gives an induced $Q_3^-$ or $K_{2,3}$ for every
non-median $k$-median graph. The frozen medico results give an isometric
Boolean cube embedding in the induced-$K_{2,3}$-free case and show that
nonempty convex subgraphs inherit a medico vertex.
[Theorem 1.2](https://arxiv.org/html/2612.06800v1#S1.Thmtheorem2) · [MedicoPartialCube](../D5/S3/Combinatorics/Graph/Distances/MedicoPartialCube.lean) · [MedicoConvexSubgraph](../D5/S3/Combinatorics/Graph/Distances/MedicoConvexSubgraph.lean)

## Gap

An induced copy fixes adjacency on its vertex set. Convexity also
requires every ambient shortest path between image vertices to stay in
the image. The paper gives $Q_3$ as an example that contains an induced
$Q_3^-$ and has no convex $Q_3^-$.
[Discussion preceding Problem 5.2](https://arxiv.org/html/2612.06800v1#S5.p3)

## Route

If an induced $K_{2,3}$ is present, its smaller part lies in distance
layers two apart from a medico root. An extra common neighbor of that
pair would give an induced $K_{2,4}$. A pair in the larger part already
has the unique common neighbor in each of its two possible layers.
These facts close every ambient shortest-path interval of the copy,
even in an infinite ambient graph.

If there is no induced $K_{2,3}$, use isometric cube labels. A medico
root satisfies the quadrangle condition. A non-medico root must fail
it, since the condition in isometric labels gives unique rooted
medians. For this implication, the root supplies nonemptiness and
distinct labels give positive graph distance and hence reachability.
A walk joining the two roots contains an edge across the two
classes. A minimal failed square and the square completions at the
neighboring root identify a three-coordinate face with one missing
offset. Any shortest walk between the seven remaining vertices keeps
their common coordinates fixed, giving convexity.

## Falsifier

A finite simple undirected induced-$K_{2,4}$-free graph with at least
one medico vertex and at least one non-medico vertex, in which every
induced $Q_3^-$ and every induced $K_{2,3}$ has an ambient shortest path
leaving the copy, would disprove the assertion.

## Evidence

The Lean statement
`D5/S3/Combinatorics/Graph/Distances/YanResolution.exists_convex_punctured_cube_or_k23` has two induced graph
embedding alternatives and imposes geodesic convexity on each
embedding's image in the original graph.
[Lean source](../D5/S3/Combinatorics/Graph/Distances/YanResolution.lean)

## Triage

### What the settlement shows

- The induced-$K_{2,3}$ branch closes every induced copy in the stated
  medico setting. Its proof uses the medico vertex and induced-$K_{2,4}$
  exclusion without requiring a non-medico vertex.
- In the induced-$K_{2,3}$-free branch, the change in quadrangle status
  across an edge locates the punctured face. This branch uses the
  isometric labelling and the two root properties.
- The paper's Theorems 1.2 and 1.3 apply independently of Problem 5.2.
  Problem 5.1 about regular $k$-median graphs remains outside this proof.

## ASSUMED-UNVERIFIED

The preregistration records a search of the primary source, local
frozen prerequisites, issues and dossiers. The related induced
obstruction in Theorem 1.2 predates this proof. Citation-forward
coverage and priority for the convex assertion remain unverified.
[Preregistration #43006](https://github.com/the-omega-institute/trureturing/issues/43006)
