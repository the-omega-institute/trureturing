---
slug: akhter-jamil-tomescu-2015-k-apex-randic
bibkey: akhterjamiltomescu2015extremal
doi: 10.48550/arXiv.1512.02127
url: https://arxiv.org/abs/1512.02127v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Incidence/IlicSimpleLineRandicRefutation.result
---

# Akhter–Jamil–Tomescu’s Randić bound for k-apex trees

## Problem

Conjecture 1 in arXiv:1512.02127v1, §2, p. 5, quantifies over every integer $k\ge2$, every integer order $n\ge4k-1$ and every finite connected simple $k$-apex tree $G$ of order $n$. Being a $k$-apex tree means there exists a set of exactly $k$ vertices whose induced deletion leaves a tree, and every vertex set of size less than $k$, including the empty set, fails that test. The claim is the conjunction of
$$
R(G)\le B(n),\qquad
R(G)=B(n)\iff G\in\widetilde{\mathcal G}_k^n,
\qquad B(n)=\frac n2-\frac{5-2\sqrt6}{6}.
$$
Here $R(G)=\sum_{uv\in E(G)}1/\sqrt{d_G(u)d_G(v)}$ counts each unordered edge once, with degrees in $G$. On this domain the equality-family condition says that all degrees are two or three and precisely two edges have unequal endpoint degrees. In Lean, $n$ is the cardinality of the finite vertex type. [Definitions](https://arxiv.org/pdf/1512.02127v1#page=2) · [Equality family](https://arxiv.org/pdf/1512.02127v1#page=4) · [Conjecture 1](https://arxiv.org/pdf/1512.02127v1#page=5)

## Motivation

The proposed bound uses the value of $R$ on graphs with degrees in $\{2,3\}$ and exactly two asymmetric edges. Another extremal question for the same unordered-edge invariant appears in Ilić’s simple line-graph problem. [Source family](https://arxiv.org/pdf/1512.02127v1#page=4) · [Ilić refutation](../D5/S3/Combinatorics/Graph/Incidence/IlicSimpleLineRandicRefutation.lean)

## Gap

The stated graph class admits degrees beyond the proposed equality profile. To refute the bound with such a graph, a deletion witness must certify the minimum over all vertex sets, including sets containing both path and apex vertices.

## Route

For each $k\ge2$, take a path on $3k-1$ vertices and add independent vertices $a_1,\ldots,a_k$. Join both path endpoints to both $a_1$ and $a_2$. In path order, attach interior blocks of sizes $2,1,3,\ldots,3$ to the corresponding apex vertices, with $k-2$ blocks of size three. This gives one degree-four vertex $a_1$ and degree three everywhere else. The graph is simple and connected, with $4k-1$ vertices and $6k-1$ edges.

Deleting the apex vertices leaves the path. For any deleted set $S$ of size $s$, the removed degree sum is $3s+\mathbf{1}_{a_1\in S}$. It double counts edges with both endpoints in $S$, so adding back their count $e(S)$ once gives
$$
|E(G-S)|-|V(G-S)|=2k-2s-\mathbf{1}_{a_1\in S}+e(S).
$$
For $s<k$ this is at least one, incompatible with the difference $-1$ for a tree.

There are four edges of degree pair $(3,4)$ and $6k-5$ of pair $(3,3)$. It follows that
$$
R(G)=\frac{6k-5}{3}+\frac4{\sqrt{12}},\qquad
R(G)-B(4k-1)=\frac{2\sqrt3-1-\sqrt6}{3}>0.
$$
In fact $24<25$ gives $2\sqrt6<5$ and hence $(1+\sqrt6)^2<12$. The $k=2$ instance has seven vertices and eleven edges, with a five-vertex path after deleting the two apices.

## Falsifier

A deletion of fewer than $k$ vertices leaving a tree, or an index of at most $B(4k-1)$ for the constructed graph, would invalidate that witness. The Lean proof checks minimum deletion size and strict excess on the same graph throughout the parameter range.

## Evidence

The private family theorem verifies the order, connectedness, minimum deletion size, degree profile and strict excess for each $k\ge2$. The public theorem specializes the family at $k=2$ and proves the literal negation of the full proposition by contradicting its bound conjunct. [Lean source](../D5/S3/Combinatorics/Graph/BoundedDegree/AkhterApexRandicRefutation.lean) · [Construction and preregistration](https://github.com/the-omega-institute/trureturing/issues/44934)

## Triage

The named conjecture has a uniform explicit counterexample at the threshold order. The known single-deletion bound and results for the Zagreb, eccentricity and zeroth-order Randić indices concern different graph classes or graph invariants. Finding the sharp replacement upper bound is a separate problem. [Literature note](../Library/GraphMetrics/akhterjamiltomescu2015extremal.md)

## ASSUMED-UNVERIFIED

The bounded literature screen yielded no earlier matching settlement or correction. The full theorem text of Liu, Tomescu and Liu's 2021 paper was unavailable, so its possible implications and publication priority remain unverified. [Literature screen](https://github.com/the-omega-institute/trureturing/issues/44934) · [Liu–Tomescu–Liu](https://doi.org/10.1016/j.dam.2020.08.024)
