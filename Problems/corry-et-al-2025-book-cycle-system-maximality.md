---
slug: corry-et-al-2025-book-cycle-system-maximality
bibkey: corry2025cycle
doi: 10.48550/arXiv.2509.11460
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/CycleSystems/CorryConjecture65.result
url: https://arxiv.org/html/2509.11460v1#S6.Thmthm5.p1.1
---

# Book cycle-system enumeration and maximality

## Problem

For every integer $n\geq 3$, form $G_n$ by gluing $n-2$ triangles along one common edge. In §6.1, Conjecture 6.5 asserts that $G_n$ has $(n-1)^{n-3}$ cycle systems and maximizes the count “among all simple graphs with $n$ vertices”. [Conjecture 6.5, statement paragraph](https://arxiv.org/html/2509.11460v1#S6.Thmthm5.p1.1)

### Statement echo

| Source clause | Lean counterpart |
| --- | --- |
| The book on $n\geq3$ vertices | `bookOn n` on `Option (Option (Fin (n - 2)))`. |
| A dependent unique union for every nonempty subfamily | `IsCycleSystem` requires a circuit of `G` contained in `UniqueUnion S` for every nonempty `S ⊆ F`. |
| Members are cycles (unions of circuits) and the family has size equal to corank | Each edge of a member lies in a circuit contained in that member. The family cardinality is `Nat.card G.edgeSet + Nat.card G.ConnectedComponent - Nat.card V`. |
| Exact book count | `book_count_exact` for every natural `n` with `3 ≤ n`. |
| Maximality over all simple graphs of the same order | `Conjecture65Maximality` quantifies over every finite vertex type of cardinality `n` and every `SimpleGraph` on it. |
| Full conjecture | `claim` conjoins the count formula and maximality. `result` proves its negation. |

## Motivation

The two assertions compare exact enumeration on one family with a uniform extremal property for the same invariant. The cycle systems are unordered families on each fixed graph, counted before taking any quotient by graph symmetries.

## Gap

The book count requires recognizing its cycle systems as trees on path labels. Maximality requires comparing the resulting count with other ways of arranging overlapping circuits.

## Route

The $n-1$ internally disjoint spine-to-spine paths partition the book edges. Its circuits are unions of two paths. Tightness in the bound obtained by deleting a member with an exclusive path label shows that every cycle-system member consists of two paths, giving the book case of Theorem 3.10. The resulting graph on path labels is a tree by the leaf criterion and the edge count. The inverse sends each labelled tree edge back to the corresponding circuit, so Cayley's formula gives the count. [Theorem 3.10](https://arxiv.org/html/2509.11460v1#S3.Thmthm10) · [Cayley's theorem on trees](https://www.cambridge.org/core/books/abs/collected-mathematical-papers/theorem-on-trees/A85B7EF5D7C826983FBB82176DDD3525)

For a triangular windmill, take one member per blade. Its leading blade is present and each earlier blade can be chosen independently. The largest index in a selected subfamily gives a whole circuit in the unique union, while the largest blade in each member recovers the indexing. This realizes the one-blade-per-component augmentation in Theorem 3.13. [Theorem 3.13](https://arxiv.org/html/2509.11460v1#S3.Thmthm13)

## Falsifier

The connected 24-blade windmill has 49 vertices and at least $2^{276}=64^{46}$ systems. The 49-vertex book has $48^{46}$ systems.

## Evidence

The Lean theorem `book_count_exact` gives the exact count. The theorem `result : ¬ claim` refutes the conjunction using the comparison on actual graph edge sets. [Preregistration #37432](https://github.com/the-omega-institute/trureturing/issues/37432)

The public result is the designated refutation result (`basis=refutes`) and is exempt from four-slot escape registration (CLAUDE.md §3.9).

The typed source binding for `book_count_exact` reports `DTR-Declared` on the checked R2 head. The source-equivalence bridge validates the registration and its continuation records an unknown residual. [Hosted current job](https://github.com/the-omega-institute/trureturing/actions/runs/46769031984/job/143078625582) · [Closure evidence for #37719](https://github.com/the-omega-institute/trureturing/issues/37719#issuecomment-7344642476)

## Triage

- **Refuted.** The enumeration clause holds for every $n\geq3$. The connected windmill refutes the maximality clause and therefore the conjunction.

### What the settlement shows

The shared hub leaves the blade edge sets disjoint. Earlier blades can be added to each member independently while the unique-union condition retains a full blade at the largest selected index. Thus connectedness of the graph still allows the blade choices that defeat maximality.

The general book enumeration survives as `D5/S3/Combinatorics/Graph/CycleSystems/BookTrees.book_count_exact`. The refutation is `D5/S3/Combinatorics/Graph/CycleSystems/CorryConjecture65.result`. The windmill lower bound gives a class with a concrete counting construction in the direction of Problem 6.6. The exact total for that class and the true extremal count are outside these results.

## ASSUMED-UNVERIFIED

Priority over David Perkinson's *Cycle systems on components of matroids* is unverified. Theorem 4.3 of the later paper settles the binary-matroid assertion in Conjecture 6.2. Its bibliography cites Perkinson’s preprint. [The later paper](https://arxiv.org/html/2609.13361v1#S4.Thmtheorem3) · [Bibliography](https://arxiv.org/html/2609.13361v1#bib.bib3)
