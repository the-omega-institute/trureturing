---
slug: fokam-souop-bitjoka-2026-multipartite-abelian-cayley
bibkey: fokamsouopbitjoka2026inducedcayley
doi: 10.48550/arXiv.2609.01486
url: https://arxiv.org/abs/2609.01486v2
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Products/CayleyIndependence.cayley_adj_iff
---

# Fokam Souop–Bitjoka complete multipartite Cayley hosts

## Problem

Remark 12 asks for the order of a smallest finite abelian Cayley host of an unbalanced complete multipartite graph.

> Determining η for unbalanced complete multipartite graphs is open; the representation-number analogue was settled in [3].

Definition 1 requires an injection preserving and reflecting adjacency. The host has a symmetric connection set omitting zero. [Remark 12](https://arxiv.org/pdf/2609.01486v2#page=6) · [Definition 1](https://arxiv.org/pdf/2609.01486v2#page=2) · [Library note](../Library/FiniteGroups/fokamsouopbitjoka2026inducedcayley.md)

## Motivation

The task is to determine $\eta(K_{a_1,\ldots,a_k})$ for every $k\ge1$ and all positive part sizes, including balanced and unbalanced inputs. [Preregistration #36075](https://github.com/the-omega-institute/trureturing/issues/36075)

## Gap

Remark 12 constructs a host of order $k\max_i a_i$. It calls that bound non-tight and compares it to the neighborhood-local floor from Theorem 6. For $K_{1,1,5}$ the paper gives a floor of $10$ and a construction of order $15$. The Lean theorem proves that $15$ is the minimum. For balanced parts the construction uses exactly the vertex count. [Remark 12](https://arxiv.org/pdf/2609.01486v2#page=6)

## Route

Take a part of attained size $M=\max_i a_i$ and choose one vertex in each part. Under an induced embedding $f$, let $B$ be the image of that largest part and $C$ the image of the chosen clique. If $b+c=b'+c'$ with $c\ne c'$, the difference $c'-c=b-b'$ belongs to the connection set by clique adjacency and is excluded by independence within the largest part. Hence $c=c'$ and cancellation gives $b=b'$. The $kM$ sums are therefore distinct.

In $\mathbb Z/(kM)$ send each vertex $(i,r)$ to $i+kr$, using $0\le i<k$ and $0\le r<a_i$. The representatives lie in $[0,kM)$ and determine $i$ and $r$ uniquely. Reduction to $\mathbb Z/k$ sends each vertex to its part index. The complement of the reduction kernel is symmetric and excludes zero. A difference lies in that complement exactly when the vertices belong to different parts.

## Falsifier

An induced embedding into a finite abelian Cayley graph of order below $kM$, or failure of the cyclic construction to give an induced embedding of order $kM$, would refute the proposed equality.

## Evidence

The Lean theorem `result` gives the cardinality of the cyclic group, an actual induced graph embedding for an admissible connection set, and the universal lower bound. [Lean source](../D5/S3/Combinatorics/Graph/CayleyGraphs/MultipartiteAbelianCayley.lean)

## Triage

Tier 1. Proved for all positive part sizes. For $k=1$ the host connection set is empty and the order is the sole part size. If all parts have size $M$, the order equals the number of vertices. For an unbalanced graph the order exceeds the number of vertices by the number of unused positions in the residue classes.

## ASSUMED-UNVERIFIED

Historical priority beyond the sources covered by the preregistration and the pinned library search remains unverified. [Preregistration #36075](https://github.com/the-omega-institute/trureturing/issues/36075)
