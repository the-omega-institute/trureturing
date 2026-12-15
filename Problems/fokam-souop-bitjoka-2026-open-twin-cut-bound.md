---
slug: fokam-souop-bitjoka-2026-open-twin-cut-bound
bibkey: fokamsouopbitjoka2026rigidity
doi: 10.48550/arXiv.2612.18350
url: https://arxiv.org/abs/2612.18350v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/CayleyGraphs/SquareGridDegree.small_regular_host
---

# Open twins at the abelian Cayley cut bound

## Problem

> Does Theorem 3.1 extend to nonregular bases, or describe the minimum hosts when the base has open twins?

The scope here is attainment of the cut bound in the open-twin branch of that question. Let $Y$ be a finite connected $k$-regular simple graph with $k\ge1$ and let $x\in V(Y)$. Assume that $X=Y-x$ is connected and has maximum degree $k$. For a positive integer $q$, let $X[q]$ be the independent $q$-fold blow-up. Classify induced embeddings of $X[q]$ into finite abelian Cayley graphs of order $q|V(Y)|$, both for a specified Cayley presentation and for existence over all presentations. [Published question](https://arxiv.org/html/2612.18350v1#S6.p5) · [Theorem 3.1](https://arxiv.org/html/2612.18350v1#S3.Thmtheorem1) · [Preregistration #44442](https://github.com/the-omega-institute/trureturing/issues/44442)

## Motivation

The lower bound in Theorem 3.1 comes from counting the edges crossing out of an induced copy in a regular host. The same type of boundary count constrains smaller regular hosts of induced square grids. At equality for a vertex deletion, every vertex in the complement supplies one clone of the deleted vertex. [Theorem 3.1](https://arxiv.org/html/2612.18350v1#S3.Thmtheorem1) · [Square-grid boundary count](../D5/S3/Combinatorics/Graph/CayleyGraphs/SquareGridDegree.lean)

## Gap

The completion statement of Theorem 3.1 allows open twins. Its Cayley characterization assumes an open-twin-free base, where the clone fibre over each base vertex is a whole stabilizer coset. With open twins a coset can contain several clone fibres. The missing data are the common size of the resulting open-twin classes and the Cayley structure of their quotient. [Theorem 3.1](https://arxiv.org/html/2612.18350v1#S3.Thmtheorem1)

## Route

For a fixed finite abelian group $A$ of order $q|V(Y)|$ and a symmetric connection set $S$ omitting zero, set $H=\{a\in A:a+S=S\}$, $\pi\colon A\to A/H$ and $T=\pi(S)$. Let $Q$ be the graph on the classes of vertices of $Y$ having identical open neighborhoods. At equality the induced embedding extends to $Y[q]$. In the host the open neighborhood of $a$ is $a+S$, so the open-twin classes are precisely the $H$-cosets. A class of $t$ base vertices gives $tq$ vertices in $Y[q]$. Adjacency descends to the quotient and $S=\pi^{-1}(T)$.

Conversely, if every class of $Y$ has size $t$, $|H|=tq$ and $Q$ is isomorphic to $\operatorname{Cay}(A/H,T)$, choose a bijection from each blown-up class to its corresponding coset. Together these bijections give a graph isomorphism that restricts to the required embedding. For existence with the group unspecified, a presentation of $Q$ on a finite abelian group $B$ gives a host on $B\times\mathbb Z/(tq)\mathbb Z$ by pulling back its connection set along the first projection. [Blueprint](../Blueprint/D5/S3/Combinatorics/Graph/CayleyGraphs/OpenTwinCutBound.md)

## Falsifier

A valid equality-order host with nonuniform base open-twin classes would contradict necessity. For a specified presentation, a counterexample in the other direction would satisfy the class-size, quotient and full-preimage conditions but admit no induced embedding.

## Evidence

`completion_at_cut_bound` formalizes the extension of the chosen induced embedding. `fixed_group_criterion` proves the equivalence with the common class size $t$, stabilizer order $tq$, quotient isomorphism and full-preimage equality. `exists_host_iff` proves the equivalence between attainment and uniform class size together with a finite abelian Cayley presentation of $Q$. [Lean source](../D5/S3/Combinatorics/Graph/CayleyGraphs/OpenTwinCutBound.lean) · [Library note](../Library/CayleyGrowth/fokamsouopbitjoka2026rigidity.md)

## Triage

Proved at equality under the regular-base and connected-deletion assumptions. The classes of the base, each expanded by a factor of $q$, are the fibres that the quotient isomorphism matches to cosets. The case $t=1$ recovers the open-twin-free classification at the bound. Nonuniform class size rules out equality for every positive $q$.

Computed example. Blow up an eight-cycle by the successive sizes $1,1,2,2,1,1,2,2$. The resulting graph has order twelve, degree three and open-twin class sizes $1,1,1,1,2,2,2,2$. Deleting a vertex from a singleton class leaves a connected graph of maximum degree three. The existence theorem therefore excludes order $12q$ for its vertex-deleted $q$-fold blow-up. [Preregistration #44442](https://github.com/the-omega-institute/trureturing/issues/44442)

## ASSUMED-UNVERIFIED

The least order when the cut bound is unattainable and the nonregular-base branch remain open here. Historical priority beyond the versioned paper, its companion and the related quotient result listed in the preregistration was unverified. [Published question](https://arxiv.org/html/2612.18350v1#S6.p5) · [Preregistration #44442](https://github.com/the-omega-institute/trureturing/issues/44442)
