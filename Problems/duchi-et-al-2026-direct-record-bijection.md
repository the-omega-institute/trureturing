---
slug: duchi-et-al-2026-direct-record-bijection
bibkey: duchilillopuertorosastrandafir2026genesis
doi: 10.48550/arXiv.2601.07938
url: https://arxiv.org/abs/2601.07938v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/CayleyColoring/RootedCoordinates
---

# A direct bijection for Duchi et al. Corollary 3.7

## Problem

> We pose as a question of interest the construction of a direct bijective proof of Corollary 3.7.

For each $n\ge 1$, fix the vertices $0,\ldots,n$ and the root $0$. Give a direct bijection from the rooted labelled trees with no doubly record-covering pair to the rooted labelled trees with $n$ a child of $0$. A doubly record-covering pair consists of two consecutive positive records in increasing label order, with the smaller a strict ancestor of the larger. [Section 6, item 1](https://arxiv.org/pdf/2601.07938v1#page=24) · [Corollary 3.7](https://arxiv.org/pdf/2601.07938v1#page=17) · [Issue #45916](https://github.com/the-omega-institute/trureturing/issues/45916)

## Motivation

Rooted coordinates index tree edges by nonroot vertices. In this question only the parent edges of the positive records are moved. The paper obtains the count using parking functions. Its bonsai decomposition and record code suggest a direct construction on the tree itself. The same construction gives a two-sided inverse and preserves the number of children of each label. [Source note](../Library/GraphMetrics/duchilillopuertorosastrandafir2026genesis.md)

## Gap

The source gives the two counts and asks for a direct bijection. The bounded literature screen verified antecedents for the attachment rule, the record code and the count. It found no explicit statement of this tree-to-tree restriction and its inverse in the sources consulted. Priority remains unverified across the full Kreweras–Moszkowski text and complete forward citations. [Issue #45916](https://github.com/the-omega-institute/trureturing/issues/45916)

## Route

Write the positive records as $r_1<\cdots<r_k=n$ and cut their parent edges. Let $B_i$ be the block rooted at $r_i$ and let $B_0=\{0\}$. Write $D_i=\bigcup_{0\le j<i}B_j$ and let $a_i$ be the old parent of $r_i$. Legal attachments have $a_i\in D_i$. For consecutive records the forbidden ancestor relation holds exactly when $a_{i+1}\in B_i$.

The source condition tightens the permissible choices to $a_{i+1}\in D_i$. The forward map moves the first attachment $0$ to the end. The inverse brings the final $0$ back to the beginning. Each direction fixes the rooted labelled blocks and is legal in its destination class, so the rotations cancel. At labels $1,\ldots,n-1$ the forward parents agree with the paper's record code. [Earlier attachment rule](../Library/GraphMetrics/lillorosastrandafir2025recordenumeration.md) · [Record code](https://arxiv.org/html/2601.07938v1#S3.SS1)

## Falsifier

A source tree with a rotated attachment outside its allowed earlier blocks, a target tree whose reverse rotation has a forbidden pair, or a failed round trip would disprove the proposed direct construction. The graph formulation also checks that both tree classes use the original label set and root.

## Evidence

`GraphTree.directBijection` transports the computable `Tree.directBijection` across the graph equivalence and the source and target predicate equivalences. The graph-tree carrier is Mathlib's connected acyclic simple graphs on `Fin (n + 1)`, rooted at $0$. The largest vertex is distinct from the root because Lean writes $n=m+1$. `GraphTree.result` proves existence of this equivalence and `GraphTree.corollary_3_7` gives the equality of cardinalities.

## Triage

- Proved for every positive $n$. Left and right attachment rotation preserve the internal parent edges, the positive record set, and every child count. For a single positive record, its attachment is $0$ and both rotations fix the tree.
- On the tree with parent list $(0,2,0,0,1)$, the forward list is $(0,2,0,1,0)$. The inverse recovers the original list. The parents at labels $3$ and $4$ change and the edge from $1$ to $2$ stays in its block.
- The larger rank-gap variant is outside the scope of this Lean result.

## ASSUMED-UNVERIFIED

The available literature establishes the antecedents cited above. The full Kreweras–Moszkowski text and complete forward citations were unavailable to the bounded screen, so historical priority for the direct tree bijection remains unresolved.
