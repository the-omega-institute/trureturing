---
slug: abiad-ghasemi-nezhad-2026-compatible-fort-collections
bibkey: abiadghaseminezhad2026fortabundance
doi: null
url: https://arxiv.org/abs/2609.11754v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Forts/CompatibleCollections.result
---

# Polynomial growth of compatible fort collections

## Problem

Aida Abiad and Sina Ghasemi Nezhad ask in Section 3, Question 1, printed page 8 of *Fort Abundance in Zero Forcing*:

> For which graphs is the number of compatible sets of forts bounded by a polynomial in the order of the graph?

[Versioned paper, p. 8](https://arxiv.org/pdf/2609.11754v1#page=8)

For a finite simple graph $G$, a fort is a nonempty vertex set $F$ such that every vertex outside $F$ has zero or at least two neighbors in $F$. A compatible collection is a nonempty set of forts in which, for every two distinct members $A,B$ and every $x\in A\cap B$, some member is contained in $(A\cup B)\setminus\{x\}$. Write $cs(G)$ for the number of such collections and $n(G)=|V(G)|$. For every family $(G_i)_{i\in I}$ of finite simple graphs, including disconnected and empty graphs, the exact characterization is

$$
\bigl(\exists C,d\in\mathbb N\;\forall i\in I,\; cs(G_i)\le C(n(G_i)+1)^d\bigr)
\quad\Longleftrightarrow\quad
\bigl(\exists N\in\mathbb N\;\forall i\in I,\; n(G_i)\le N\bigr).
$$

A real polynomial of degree at most $d$ on nonnegative integer inputs is bounded above by $C(n+1)^d$ for a natural $C$ at least the sum of its absolute coefficients. Conversely, $C(n+1)^d$ is a polynomial, so this gives the uniform polynomial interpretation of the question.

## Motivation

Each singleton fort gives a distinct compatible collection. The paper studies arbitrary forts because the corrected assumption in the maximum-nullity application concerns supports of null vectors. Let $M(G)=1+|\operatorname{Fort}(G)|$, so $M(G)\le 1+cs(G)$. A uniform exponential lower bound on $M(G)$ suffices to decide polynomial growth. [Section 3 and Lemma 3.1](https://arxiv.org/html/2609.11754v1#S3)

## Gap

The paper proves exponential lower bounds for trees, connected non-star graphs of bounded maximum degree, and connected graphs with minimum degree linear in the order. Section 3 leaves open whether any family with unbounded orders has polynomially many compatible collections. The preregistration documents the bounded literature and repository search for a universal settlement. [Corollary 3.11](https://arxiv.org/html/2609.11754v1#S3.Thmtheorem11) · [Preregistration #35657](https://github.com/the-omega-institute/trureturing/issues/35657)

## Route

In a connected graph of order at least three, let $K$ be the degree-at-least-two vertices and $L$ the leaves. Choose a maximum independent set $I$ in $G[K]$, then a maximum independent set $J$ in $G[K\setminus I]$. Put $a=|I|$ and $b=|K\setminus(I\cup J)|$. The same family of empty-or-fort sets admits three injections.

1. Complement any subset of $I$. Every omitted vertex retains all of its neighbors and has degree at least two, yielding $2^a$ choices.
2. Adjoin any subset of $K\setminus(I\cup J)$ to $L\cup I\cup J$. Outside vertices have distinct neighbors in $I$ and $J$ by maximality in their respective induced graphs, yielding $2^b$ choices.
3. Reserve one leaf per vertex that supports a leaf. Choose any subset of the unreserved leaves and add each reserved leaf exactly when its support would see an odd number of selected leaves. Every non-leaf sees an even number of selected leaves, and every unselected leaf has an unselected support. Deleting the reserved leaves recovers the chosen subset. This yields $2^r$ choices, where $r$ is the number of unreserved leaves.

All supports lie in $K$, so $|L|\le |K|+r$. Since $|J|\le a$, we have $|K|\le 2a+b$ and $n(G)\le 4a+2b+r$. The three bounds with multiplicities four, two, and one give $2^{n(G)}\le M(G)^7$. The connected cases of order one and two have the empty and full sets. In general, restriction to components and union are inverse on empty-or-fort subsets, since every neighbor lies in its own component. Multiplying over the components gives the same inequality, including the empty graph.

If orders are unbounded, the seventh power of any proposed polynomial majorant plus one is eventually smaller than $2^{n(G)}$. If $n(G)\le N$ throughout the family, there are at most $2^N-1$ nonempty vertex subsets per graph. Counting all their nonempty subcollections gives the uniform bound $2^{2^N-1}-1$.

## Falsifier

A finite simple graph with $M(G)^7<2^{n(G)}$ would contradict the finite bound. A family of unbounded orders with one polynomial bounding $cs(G_i)$ for every member would contradict the characterization. For the exact product, a vertex whose selected-neighbor count changed under restriction to its component would invalidate the proposed restriction argument.

## Evidence

All three Lean declarations are in `D5/S3/Combinatorics/Graph/Forts/CompatibleCollections`. The component product is `card_emptyOrForts_eq_prod`, the integer bound is `two_pow_card_le`, and the uniform characterization is `result`. The typed Proved claim refers to `result`. The Reg mirror records the three source-equivalence bindings. [Lean source](../D5/S3/Combinatorics/Graph/Forts/CompatibleCollections.lean) · [Blueprint](../Blueprint/D5/S3/Combinatorics/Graph/Forts/CompatibleCollections.md) · [Library note](../Library/Asymptotics/abiadghaseminezhad2026fortabundance.md)

## Triage

Tier 1. Theorem. Question 1 on arbitrary forts is proved by `D5/S3/Combinatorics/Graph/Forts/CompatibleCollections.result`.

### What the settlement shows

- **Proved.** The leaf parity injection supplies the count left over after the two core constructions. The resulting `D5/S3/Combinatorics/Graph/Forts/CompatibleCollections.two_pow_card_le` adds a single universal lower bound to the restricted exponential bounds in Section 3.
- **Proved.** The product `D5/S3/Combinatorics/Graph/Forts/CompatibleCollections.card_emptyOrForts_eq_prod` preserves all component choices, including a component's empty choice. Thus the same obstruction to polynomial growth applies to disconnected graph families of unbounded order.
- **Open here.** The optimal universal exponential rate for the number of forts is unsettled here. The earlier Hicks et al. question asks about inclusion-minimal forts, and Section 4 studies the number of minimal forts in a tree. These counts have separate scope from the arbitrary-fort classification. [Question 1](https://arxiv.org/html/2609.11754v1#Thmquestion1) · [Section 4](https://arxiv.org/html/2609.11754v1#S4)

## ASSUMED-UNVERIFIED

Priority beyond the bounded search recorded in the preregistration is unverified. [Preregistration #35657](https://github.com/the-omega-institute/trureturing/issues/35657)
