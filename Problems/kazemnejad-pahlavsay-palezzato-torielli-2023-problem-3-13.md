---
slug: kazemnejad-pahlavsay-palezzato-torielli-2023-problem-3-13
bibkey: kazemnejad2023middleouterconnected
doi: 10.48550/arXiv.2308.02127
url: https://arxiv.org/abs/2308.02127v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Domination/HypercubeWellTotalDomination.TotalDominates
---

# Kazemnejad, Pahlavsay, Palezzato and Torielli’s Problem 3.13

## Problem

> Characterize the trees T of order n with γ_tc(M(T)) = n.

For every finite simple tree $T$ of order $n\ge 2$, the equality holds exactly when $T$ is isomorphic to the graph obtained from a finite tree by attaching one fresh leaf to each vertex. The base can have order one. The one-vertex input tree has no total dominating set, so the minimum in Definition 1.1 is undefined there. [Problem 3.13, §3, p. 9](https://arxiv.org/pdf/2308.02127v1#page=9)

## Motivation

Total domination requires every vertex, including each selected vertex, to have a neighbor in the selected set. Outer connectivity requires a nonempty connected induced complement. The middle graph includes the original vertices, an edge vertex for each original edge, incidence edges, and adjacency between edge vertices with a common endpoint. [Definitions 1.1–1.2](https://arxiv.org/pdf/2308.02127v1#page=2)

## Gap

Theorem 4.1 gives sufficiency for coronas of connected graphs whose bases have order at least two. Problem 3.13 also asks for necessity on finite trees and includes the two-vertex tree. [Theorem 4.1, p. 9](https://arxiv.org/pdf/2308.02127v1#page=9)

## Route

Let $R$ be the connected complement of a feasible set, and let $S$ consist of the original vertices retained in $R$ and the endpoints of retained edge vertices. The retained edges connect $S$. Since $T$ is a tree, they include every edge internal to $S$. Total domination now forces every vertex in $S$ to have an outside neighbor.

Let $k$ be the largest size of such a connected set $S$. The middle graph has $2n-1$ vertices, and $R$ has at most $2|S|-1$. For a maximizing $S$, retain all its vertices and internal edges. The complement then achieves size $2(n-k)$ and totally dominates the middle graph, while the retained middle graph of $T[S]$ is connected.

Each vertex of $S$ can choose a distinct outside neighbor, since a common outside neighbor would close a cycle through $T[S]$. Thus $2k\le n$. When $2k=n$, the chosen neighbors exhaust the outside, and the internal edges and the chosen edges form a spanning tree. Minimal connectedness identifies that spanning tree with $T$. The base vertex set of a corona supplies the reverse implication.

## Falsifier

A finite tree of order at least two with equality and without a one-leaf corona decomposition would falsify necessity. A finite tree corona whose minimum exceeds or falls below its order would falsify sufficiency. The formula would also fail if a feasible complement exceeded $2k-1$ or if no feasible set attained $2(n-k)$.

## Evidence

The owner’s `result` proves both directions with the original tree order and a graph isomorphism to an ordinary one-leaf corona. Its private lemma `gammaTC_formula` proves the minimum formula by a lower bound for every feasible set and construction of an attaining set. Its private lemma `touched_saturation` supplies both connectedness of the touched induced graph and saturation of its internal edges. At order two the minimum is two, and the corona base is a singleton. [Lean owner](../D5/S3/Combinatorics/Graph/Domination/KazemnejadMiddleTreeDomination.lean)

## Triage

Tier 1. The published question is a named classification. The equality case and the minimum formula apply to all finite nontrivial trees. The saturation lemma applies to acyclic graphs without finiteness or total-domination hypotheses. [Library note](../Library/GraphInvariants/kazemnejad2023middleouterconnected.md)

## ASSUMED-UNVERIFIED

Publication priority remains unverified. The source and bounded arXiv and Crossref searches identified related results, including work on connected and outer-connected domination and total domination of middle graphs. The search found the corona direction in Theorem 4.1 and did not identify another full classification. OpenAlex reports one citing work. The citing-work request and the Semantic Scholar request returned HTTP 429 in the preregistration check. [OpenAlex record](https://openalex.org/W4385644199) · [Related preprint](https://arxiv.org/abs/2206.15439)
