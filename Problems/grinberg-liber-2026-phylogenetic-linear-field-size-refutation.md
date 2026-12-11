---
slug: grinberg-liber-2026-phylogenetic-linear-field-size-refutation
bibkey: grinbergliber2026phylogenetic
doi: 10.48550/arXiv.2612.02365
url: https://arxiv.org/abs/2612.02365v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/LinearFieldSizeRefutation.result
---

# The linear field-size suggestion for concave phylogenetic maximizers

## Problem

Immediately before Question 6.2, Grinberg and Liber “ask (e.g.) whether it suffices that the field has size ≥ |X|”. The suggestion is that for every finite rooted tree, selected leaf set $X$, discretely concave family of edge functions valued in a totally ordered abelian group, and field $F$ with $|F|\ge |X|$, there is one square matrix over $F$ with columns labelled by $X$. For every $S\subseteq X$, the determinant on the first $|S|$ rows and the columns of (S) is nonzero exactly when (S) maximizes the original sum of edge scores among subsets of size $|S|$. This quantifies over all ties and all cardinalities. [Source, §§1 and 6](https://arxiv.org/html/2612.02365v1#S6)

## Motivation

Theorem 1.1 gives a rational matrix with nonnegative initial-row minors realizing the maximizing subsets. Section 6 cites the $|F|\ge |X|$ guarantee in the ultrametric-perimeter setting and asks how far finite-field guarantees extend to general concave phylogenetic functions. [Theorem 1.1](https://arxiv.org/html/2612.02365v1#S1.Thmtheorem1) · [Grinberg, Theorem 3.1](https://arxiv.org/pdf/2001.05535v5)

## Gap

The rational representation gives the required minor supports in characteristic zero. The linear size suggestion demands that the support be realizable even over every finite field of size at least $|X|$. One size layer can already impose the erasure-correction constraints of a maximally recoverable local reconstruction code.

## Route

Select all 45 leaves in a tree with three groups of 15. Use the integer score $\phi(k)=\min(k,14)-k$ on each root-to-group edge, for $0\le k\le15$. Give each terminal edge the zero function. The successive losses $\phi(j-1)-\phi(j)$ are zero for $1\le j\le14$ and one for $j=15$. The original score is minus the number of fully selected groups. At size 39, a set taking 13 from every group attains zero. Thus the maximizing sets at size 39 are exactly the sets taking at most 14 from each group.

Over $\mathbb F_{47}$, suppose a matrix represents the maximizers. Its first 39 rows have independent 39-column subsets exactly at the capped selections. Every 14 columns in one block extend to a capped selection. Independence of a full block of 15 would let it extend to a column basis and violate the cap. Each block therefore has rank 14 and has a local check with every coefficient nonzero. Every set of six erased coordinates meeting all three blocks has an independent complement, so restriction to that complement is injective on the row code.

The dimension-39 row space lies in the dimension-42 common kernel of the three local checks. In the dimension-three quotient, a pair within a block gives a direction supported on that pair before quotienting. Correcting erasure patterns of shape $(4,1,1)$ gives independence for the directions from any two distinct pairs within a block. Patterns of shape $(2,2,2)$ give independence for every triple drawn one per block. Each block thus gives 105 distinct projective directions. For a uniformly sampled nonzero linear functional, the expected number of families met by its kernel is at least $3\cdot30240/42883>2$. This follows by counting the first two incidence moments and applying Cauchy–Schwarz. A common kernel then contains a direction from each family, contradicting the independence of the triple. [Finite incidence proof](../D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ProjectiveIncidenceOverF47.lean) · [Quotient proof](../D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ThreeBlockRank39Obstruction.lean)

The coding-theory correspondence gives $(n,r,h,a,q)=(45,15,3,1,47)$ in Gopi–Guruswami–Yekhanin's notation. Their Proposition 3.2, equation (6), gives $q\ge(3/2-1)\binom{15}{2}-4=97/2$. The finite incidence argument proves the required obstruction directly in Lean. [Lower-bound note](../Library/LinearAlgebra/gopiguruswamiyekhanin2018mrlrc.md)

## Falsifier

A $39\times45$ matrix over the field of order 47 whose independent 39-column sets are exactly the capped sets would contradict the obstruction. Any matrix representing all size layers of the specified tree would supply such a matrix by restricting to the first 39 rows.

## Evidence

The closed Lean definition `claim : Prop` states the field-size suggestion for the shared tree and root-minor model. The theorem `result : ¬ claim` specializes the quantifiers to $\mathbb Z$, the 45-leaf tree and $\mathbb F_{47}$, then applies `no_rank39_score_representation`. The source bridge identifies the prefix determinant with independence after relabelling the columns in depth-first order. [Formal refutation](../D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/LinearFieldSizeRefutation.lean) · [Primary literature note](../Library/LinearAlgebra/grinbergliber2026phylogenetic.md)

## Triage

### What the settlement shows

The linear-size suggestion fails even in a single cardinality layer. The cap creates three separate local dependencies, and erasure correction would require three families of directions in a common three-dimensional quotient with every transversal triple independent. The field of order 47 is too small for that incidence pattern. The refutation is `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/LinearFieldSizeRefutation.result`.

The same witness rules out a uniform guarantee over every field with $|F|\ge C|X|$ for $C\le47/45$. The fixed-instance theorem leaves open whether larger linear thresholds suffice. Grinberg–Liber's rational result and the cited ultrametric-perimeter guarantee still apply in their original settings. The characteristic-independent sufficient bound $|F|\ge 2^{|X|}$ for the general model belongs to the separate `Representation.result` theorem. [Question 6.2 and the sufficient bound, #42780](https://github.com/the-omega-institute/trureturing/issues/42780) · [Linear suggestion, #42878](https://github.com/the-omega-institute/trureturing/issues/42878)

## ASSUMED-UNVERIFIED

Priority for the specific phylogenetic counterexample remains unverified beyond the sources linked here.
