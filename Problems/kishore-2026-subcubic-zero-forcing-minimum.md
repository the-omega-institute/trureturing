---
slug: kishore-2026-subcubic-zero-forcing-minimum
bibkey: kishore2026zeroforcing
doi: 10.48550/arXiv.2612.21558
url: https://arxiv.org/html/2612.21558v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/GeneralizedPetersen/ZeroForcingThree.IsZeroForcing
---

# First log-concavity failure for a subcubic complement

## Problem

Find the least order $n$ for which some finite simple subcubic graph $H$
of order $n$ has $c_j^2<c_{j-1}c_{j+1}$ at an index $1\le j<n$. Here
$c_j$ is the coefficient of degree $n-j$ in the ordinary zero-forcing
polynomial of $H^c$. It counts the $j$-element white sets whose blue
complements force all vertices in $H^c$. Both connected and disconnected
$H$ are in scope. Kishore asks this question after Proposition 5, which
gives failures from order 36 onward. [Preprint](https://arxiv.org/html/2612.21558v1#S3.p7.1) · [Issue #44629](https://github.com/the-omega-institute/trureturing/issues/44629)

## Motivation

The threshold determines the first failure in the sparse-complement
class considered by Kishore, including complements with many components.

## Gap

Proposition 5 gives an upper bound of 36. A sharp threshold needs both
a witness at the proposed order and a universal inequality at every
smaller order.

## Route

### Upper bound

On vertices $0,\ldots,34$, take a complement with a cycle
$0,1,2,3,0$, edges $04$ and $15$, nine disjoint paths on three vertices
and one disjoint edge. The number $c_j$ counts initially white sets of
size $j$ whose complementary blue set forces the whole graph. The white
counts are $(1,35,585,190,62)$ followed by zeros. At rank three,
$190^2=36100<36270=585\cdot62$. [Lean witness](../D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicLogConcavity.lean)

### Lower bound

A strict failure must occur at white rank three and needs at least five
vertices. The rank-two inequality holds for ordinary zero forcing on
every finite simple graph. The rank-three inequality follows if each
complement component passes the bound using the full number
$\binom n2$ of pairs and its own contributions to successful triples and
quadruples. At either rank the contribution is the internal count plus
the outside vertex count times the number of successful internal
residues with a common complement neighbor. The residue is an eligible
pair for a triple and a productive triple for a quadruple.
[Rank and component reduction](../D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicLogConcavity.lean) · [Component formulas](../D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.lean)

Fix a connected component of the subcubic graph $H$. Let $m$ be its
order, $q$ its eligible-pair count, $s$ the number of pairs in its
productive triples, $t$ its productive-triple count, and $x,y$ its
rank-three and rank-four contributions. The component forms of Kishore's
Lemma 4(1) and (2) give $(n-4)s+3t\le 3x$ and
$(n-12)s+13t\le x+(12-n)s$ for $n\ge 5$, using natural subtraction.
The eligible-graph calculation gives $(n-9)q+4t\le x$ for $n\ge 9$.
[Incidence bounds](../D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicIncidenceBounds.lean) · [Kishore, Lemma 4](https://arxiv.org/html/2612.21558v1#Thmthm4)

The eligible graph on a complement component has at most two connected
components when it has an edge. In the presence of a productive triple,
connectivity-preserving triangle deletions give
$m+t\le q+2+\lfloor t/4\rfloor$. Together these bounds imply that any
component with $x^2<\binom n2 y$ has at most nine vertices at ambient
order 11 and at most eight at ambient orders 12 through 34. At ambient
orders five through ten the ambient order itself bounds the component.
[Eligible graph](../D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicEligibleGraph.lean) ·
[Size reduction](../D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicSizeReduction.lean)

Lean proves that order 35 admits a strict failure and that every smaller
order satisfies the log-concavity inequalities at all interior indices.
Coverage through order ten gives an
isomorphic representative for each remaining component. For a
representative of order $m$, the checker recomputes its four profile
counts and verifies $\binom n2 y\le x^2$ at every ambient order
$\max(5,m)\le n<35$. There are 2,571 representatives and 65,602 such
inequalities. The component transport theorem transfers the bounds
along the isomorphisms.
[Catalog coverage](../D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicCatalog.lean) ·
[Exact minimum](../D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicMinimum.lean)

## Falsifier

An ordinary zero-forcing log-concavity failure at an order below 35,
with complement of maximum degree at most three, would contradict the
lower bound.

## Evidence

The exact theorem combines the rank-three reduction, component score
checks, isomorphism transport, and the order-35 witness.
[Exact minimum](../D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicMinimum.lean)

## Triage

The theorem concerns ordinary zero forcing on finite simple graphs
with subcubic complements.

## ASSUMED-UNVERIFIED

The Lean theorem settles only the stated degree range. No threshold
for larger complement maximum degree is claimed here.
