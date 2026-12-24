---
slug: agarwal-basak-dubey-ghosh-ladder-cut3-shellability
bibkey: agarwalbasakdubeyghosh2026laddercuts
doi: 10.48550/arXiv.2612.16996
url: https://arxiv.org/abs/2612.16996v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderCircles
---

# Shellability of the three-cut complexes of circular and Möbius ladders

## Problem

Question 9.3 appears in Agarwal, Basak, Dubey and Ghosh’s *The k-cut complexes of circular and Möbius ladders*, arXiv:2612.16996v1.

> Is $\Delta_{k}(G^{t}_{n})$ shellable for all $n\geq 5$ and $3\leq k\leq 2n-5$?

This dossier addresses the specialization $k=3$. For every natural number $n\geq 5$ and both values of $t\in\{0,1\}$, is $\Delta_3(G^t_n)$ shellable? The choice $t=0$ gives the circular ladder $CL_n$, and $t=1$ gives the Möbius ladder $M_{2n}$. Both choices allow every $n$ in the stated range. [Question 9.3 in the versioned source](https://arxiv.org/html/2612.16996v1#S9.Thmtheorem3)

## Motivation

The paper proves a wedge-of-spheres homotopy type in the range of Question 9.3 using discrete Morse theory on the Alexander dual. It reports independently checked shelling orders found by randomized greedy search for $n\in\{5,6\}$, both seams, and $3\leq k\leq 2n-5$. An explicit order for $k=3$ gives the shellability conclusion uniformly in $n$ and explains how the seam enters the exchange. [Theorem 1.1 and Section 9.3](https://arxiv.org/html/2612.16996v1)

The physical row model `BipartiteLadder.rowGraph`, defined in `BipartiteLadderRows`, uses rungs, rails, and a Boolean seam on `Fin n × Bool`. Working directly in the physical rows lets the argument cover all combinations of size and seam in the question.

`BipartiteLadderCircles` is the related frozen result for the bipartite codimension-three branch of Question 9.2. At $k=2n-3$, its facets are three-vertex sets whose complements induce disconnected graphs. In the $k=3$ case of Question 9.3, the facets are complements of triples that themselves induce disconnected graphs.

## Gap

Each facet of $\Delta_3(G)$ is $V(G)\setminus T$ for a three-element set $T$ such that the induced graph $G[T]$ is disconnected. The formalization makes those complements correspond bijectively to the maximal nonempty faces of `sourceCut3`. All complements have $2n-3$ vertices. Shellability requires a facet order with the pairwise ridge property for every size and seam in scope.

For every earlier facet $F_i$ and later facet $F_j$, the criterion is

$$
\forall i<j\quad\exists \ell<j\quad\exists w\in F_j\setminus F_i
\quad F_j\setminus F_\ell=\{w\}.
$$

Then $F_j\cap F_\ell=F_j\setminus\{w\}$ is a ridge containing $F_i\cap F_j$. For each facet after the first, this is equivalent to its simplex intersecting the union of earlier facet simplices in a pure codimension-one subcomplex. Every earlier intersection is contained in one of these ridges. Conversely, a ridge containing an earlier intersection lies in some earlier facet, so the unique vertex it omits gives $w$. The Lean predicate `IsPureShellableOfRank` also requires a nonempty finite enumeration bijective with all facets, each of the stated cardinality.

## Route

1. Use the physical rows $a_i=(i,0)$ and $b_i=(i,1)$ in the order $a_0,a_1,\ldots,a_{n-1},b_{n-1},\ldots,b_0$. A disconnected triple induces at most one edge. Group these triples by their least vertex $u$ and order the blocks by $u$.
2. In each block, rank the other vertices with nonneighbors of $u$ first and neighbors of $u$ second. Break ties by the same vertex order. Within the $u=a_1$ block, put the seam neighbor $q$ of $a_0$ ahead of both groups. Here $q=a_{n-1}$ for the circular seam and $q=b_{n-1}$ for the Möbius seam. Sort the two remaining vertices by this rank and compare sorted pairs lexicographically.
3. Move the single triple $E=N(a_0)=\{a_1,b_0,q\}$ to the end of the entire order. Its three vertices form an independent set. The promotion uses that $q$ misses both later neighbors of $a_1$, namely $a_2$ and $b_1$. A triple formed by $a_1$, $q$, and any other vertex later than $a_1$ has at most one edge. Taking $b_0$ as that other vertex gives the final triple, so every other choice is available in the ordinary part of the block.
4. For any earlier triple $S$ and later triple $T$, find $U$ earlier than $T$ and $w\in S\setminus T$ with $U\setminus T=\{w\}$. For ordinary triples in different blocks, use the smaller minimum of $S$. Cubic degree and the earlier-neighbor property ensure it misses a member of $T$, with $E$ treated separately. Within a block, the pair order gives an exchange using the first earlier tail vertex when the tails are disjoint. If the tails share a vertex, $S$ itself is a witness. For $T=E$, choose $w\in S\setminus E$ different from $a_0$. Only $a_0$ is adjacent to every member of $E$, so this $w$ misses at least one member and permits an ordinary replacement triple.
5. Take complements in this order. The identities $T^c\setminus S^c=S\setminus T$ and $T^c\setminus U^c=U\setminus T$ turn the exchange on triples into the ridge criterion.

## Falsifier

Failure of the proposed order would be an exact choice of $n\geq 5$, a seam, and an earlier and later pair of disconnected triples $S,T$ such that every admissible $U$ earlier than $T$ fails the singleton exchange with a vertex in $S\setminus T$. A counterexample to the scoped mathematical claim would require such a ladder whose complex admits no shelling order.

## Evidence

The canonical scoped Make build passed all four selected modules, the two D5 modules and their two Reg modules. The scoped report at `.lake/research-dec12-continuation-1658/ladder-canonical-report/scoped-lean-report.json` records both source-equivalence registrations as `declared_validated`.

- `LadderCut3Order.exists_ordered_disconnected_triples`. [Reg order module](../Reg/D5/S3/Combinatorics/Graph/LadderCut/LadderCut3Order.lean)
- `BipartiteLadder.sourceCut3_shellable`. [Reg shelling module](../Reg/D5/S3/Combinatorics/Graph/LadderCut/LadderCut3Shelling.lean)

Both theorems have axiom closure `propext`, `Classical.choice`, and `Quot.sound`. Lean printed the following endpoint signature.

```lean
BipartiteLadder.sourceCut3_shellable (n : ℕ) (hn : 5 ≤ n) (twisted : Bool) :
  (BipartiteLadder.sourceCut3 n hn twisted).IsPureShellableOfRank (2 * n - 3)
```

`exists_ordered_disconnected_triples` supplies the nonempty enumeration and ordered exchange. The main theorem carries the enumeration to facets by taking complements and supplies their common rank using `sourceCut3_facet_card`. The Scribe draft binds this dossier’s slug with `ResolutionKind.Proved` on `D5/S3/Combinatorics/Graph/LadderCut/LadderCut3Shelling.sourceCut3_shellable`.

The delivery uses `admission_basis: escape-witness`. The substantive new witness `rowLocalFacts` proves the local adjacency facts for both seams, which `sourceCut3_shellable` consumes through `exists_ordered_disconnected_triples`. Issue #43649 records the source, scope, estimates, and literature check. The tier annotation was added after the probe and is independent of this admission basis. [Delivery issue #43649](https://github.com/the-omega-institute/trureturing/issues/43649)

## Triage

- **Proved in the Lean delivery sources.** For $k=3$, the complex is pure shellable of rank $2n-3$ for every $n\geq 5$ and both seams. The order uses the three-vertex connectivity criterion and local ladder adjacency, which makes a parity restriction unnecessary.
- **Adjacent result.** Question 9.2 asks about the homotopy type at $k=2n-4$ for non-bipartite ladders and at $k=2n-4$ and $k=2n-3$ for bipartite ladders. Question 9.3 asks about shellability for both ladder families over $3\leq k\leq 2n-5$. [Question 9.2](https://arxiv.org/html/2612.16996v1#S9.Thmtheorem2)
- **Research leads.** The generalized arguments for $k=4,5$ are separate leads. The resolution in this dossier covers only the $k=3$ instance of the paper’s range.

## ASSUMED-UNVERIFIED

- CI, freeze, and Scribe compilation and emission remain pending PR verification.
- Source comparison used the cached HTML of arXiv:2612.16996v1. arXiv currently lists v1 as the sole version. The literature check recorded in issue #43649 is limited to the sources inspected there. Coverage of the wider literature remains unverified. [arXiv version history](https://arxiv.org/abs/2612.16996) · [Delivery issue #43649](https://github.com/the-omega-institute/trureturing/issues/43649)
