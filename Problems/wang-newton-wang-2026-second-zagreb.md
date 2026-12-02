---
slug: wang-newton-wang-2026-second-zagreb
bibkey: wangnewtonwang2026secondzagreb
doi: 10.48550/arXiv.2611.05057
url: https://arxiv.org/pdf/2611.05057v2#page=15
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/SecondZagreb/WangNewtonWang.balancedHubGraph_unique_maximizer
---

# Eventual uniqueness of the balanced second Zagreb maximizer

## Problem

> For every integer $q\ge3$, there is an integer $n_q$ such that
> $H_{n,q}$ is the unique graph with the largest second Zagreb spectral
> radius among connected graphs of order $n\ge n_q$ with cyclomatic
> number $q$.

[Conjecture 6.1, §6, printed p. 15](https://arxiv.org/pdf/2611.05057v2#page=15)

### Statement echo and clause correspondence

- The universal integer $q\ge3$ and orders $n\ge n_q$ are represented
  by natural numbers. `ConjectureSixOne` requires $n_q\ge q+2$, the
  domain of the paper's $H_{n,q}$. Raising an existential threshold
  to $q+2$ preserves the eventual statement.
- `SimpleGraph (Fin n)` represents the full finite simple comparison
  class after labelling its $n$ vertices. The assumptions are
  connectedness and `graphExcess G = (q : ℤ)`, where
  `graphExcess` is the integer $|E|-|V|+1$.
- `zagreb` uses real endpoint degrees, with product $d(u)d(v)$ on each
  edge and zero on other pairs. `zagrebRadius` takes the spectral
  radius over the complex spectrum and returns its real value. For
  this entrywise nonnegative symmetric matrix the spectral radius is
  the largest eigenvalue, as used in the paper.
- `hubGraph` gives the two spine vertices their common edge and gives
  each of the $q$ common neighbours exactly the two spine neighbours.
  The other $n-q-2$ vertices are leaves, with the ceiling half at the
  first spine vertex and the floor half at the second. This is the
  paper's book, whose independent common neighbours are specified in §1.
- `balancedHubGraph_unique_maximizer` proves order $n$, connectedness
  and cyclomatic number $q$ for the model. It compares its radius
  with every graph in the class, and equality holds exactly when there
  is a graph isomorphism. Its single sufficient threshold is
  $10^{14}(q+1)^2$. Taking this value as $n_q$ and using the forward
  direction of the equality characterization gives `ConjectureSixOne`.

[Graph and matrix definitions, pp. 1–3](https://arxiv.org/pdf/2611.05057v2#page=2)

## Motivation

Theorem 1.1 identifies the exceptional small orders and the balanced
book maximizer for $q=0,1,2$. The observations in §6 give small-order
exceptions to the proposed book maximizer at $q=3$.

## Gap

The conjecture allows every fixed $q\ge3$. Maximizing the largest matrix
entry alone leaves open the contribution of the other edges to the spectral
radius. Shen and Shan give structural restrictions for general $q$ in
Theorem 6.2 and Corollary 6.3. Their Conjecture 6.7 concerns cyclomatic
numbers $0,1,2$ for a broader weight family.
[Shen–Shan](https://arxiv.org/abs/2403.13525)

## Route

A Rayleigh test vector gives a lower bound for the balanced book. A
degree-excess decomposition uses that bound to localize a large-degree
adjacent pair in any competitor with at least the balanced radius.
The block estimates exclude all edges disjoint from that pair.
Connectedness now classifies every other vertex by attachment to one
or both endpoints, and the edge count gives $q$ common neighbours.
The Schur determinant polynomial is equation (3.2) of the source
paper. Lemma 3.1 gives its determinant expression, and Lemma 3.2 uses
monotonicity in the spine degree product for $q=0,1,2$. Under the
explicit threshold the Lean comparison treats $q\ge3$. At the
competitor's positive radius the polynomial vanishes. The balanced book supplies a nonnegative value at the same
parameter. Strict decrease of the comparison polynomial in the spine
degree product forces the optimal product and hence the rounded half
split. Exchanging the spine vertices gives the equality class.

## Falsifier

At an order satisfying the displayed threshold, a connected simple
graph of cyclomatic number $q\ge3$ with larger radius, or with equal
radius and a different isomorphism class, would contradict the endpoint.

## Evidence

- The pinned source and exact comparison are recorded in the Library
  note `wangnewtonwang2026secondzagreb`. [Versioned source](https://arxiv.org/pdf/2611.05057v2#page=15)
- The Lean endpoint is `D5/S3/Combinatorics/Graph/SecondZagreb/WangNewtonWang.balancedHubGraph_unique_maximizer`.
  [Preregistered problem #38139](https://github.com/the-omega-institute/trureturing/issues/38139)

## Triage

The explicit sufficient threshold follows from the uniform competitor
localization and exterior-edge exclusion. The determinant comparison then
settles the equality case within the full two-hub class. The least
sufficient threshold for each $q\ge3$ remains open here.

## ASSUMED-UNVERIFIED

The bounded literature search recorded in #38139 found no earlier proof
of Conjecture 6.1 in the sources examined. Priority beyond that search
remains unverified. [Literature search](https://github.com/the-omega-institute/trureturing/issues/38139)
