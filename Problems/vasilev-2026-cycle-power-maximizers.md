---
slug: vasilev-2026-cycle-power-maximizers
bibkey: vasilev2026cyclepowers
doi: 10.55630/mem.2026.55.078-084
url: https://arxiv.org/abs/2601.06912v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/PowerGraphs/CycleFourthIsoperimetry.classification
  - D5/S3/Combinatorics/Graph/Walks/MatchingCliqueCycle.cycle_distance
---

# Maximizers of induced edges in powers of cycles

## Problem

For positive integers $n,s,k$ with $s<n$ and $k\le n$, characterize the $k$-vertex sets that maximize the number of induced undirected edges in $C_n^s$. The vertices are `Fin n`, and distinct vertices are adjacent when their shortest-walk distance in the cycle is at most $s$. Vasilev asks for this classification immediately after Theorem 1. [Published question](https://arxiv.org/html/2601.06912v1#S1.p4.1) · [Proceedings, p. 79](https://doi.org/10.55630/mem.2026.55.078-084) · [Issue #43578](https://github.com/the-omega-institute/trureturing/issues/43578)

## Motivation

Vasilev's Theorem 1 establishes that every set of $k$ consecutive vertices attains the maximum in the stated range. The example $\{1,3,5\}$ at $(n,s,k)=(6,2,3)$ exhibits a noninterval maximizer. [Theorem 1 and example](../Library/AdjacencyProduct/vasilev2026cyclepowers.md)

## Gap

The equality cases for variable radius and all admissible sizes are the subject of #43578. The repository's fixed-power classifications cover specific size ranges. For example, the fourth-power result covers $n\ge10$ and $5\le k\le n-5$. Makai, Pasch, Petrova and Schiller establish interval optimality at fixed radius $r\ge4$ for sufficiently large cycles. [Fourth-power dossier](vasilev-2026-cycle-fourth-interior-maximizers.md) · [Makai–Pasch–Petrova–Schiller, Lemma 10](https://arxiv.org/html/2502.14515v1#Thmtheorem10)

## Route

For $2s<n$, the graph is $2s$-regular. Summing degrees over $U$ gives $2s|U|=2e_s(U)+|\partial U|$, where $\partial U$ is the cut between $U$ and its complement. The deficit $s|U|-e_s(U)$ is half the cut size and agrees for both colors. Deleting a vertex and relabeling the survivors in order can only shorten the two cyclic arcs between each pair of survivors. The opposite color keeps its size and all its old edges, so computing the deficit on that color shows it cannot increase. The graph stays $2s$-regular throughout the reduction.

A noninterval has four vertices in cyclic order that alternate in membership in $U$, with either color first. Above order $2s+3$, one color has more than $s+1$ vertices. Since $s\ge1$, that color has a vertex outside the four witnesses that can be deleted while keeping both sizes at least $s+1$. The resulting coloring at order $2s+3$ has color sizes $s+1$ and $s+2$ and retains the alternating quadruple, two vertices in each color.

At order $2s+3$, the complement graph is an odd cycle in step $h=s+1$. The relation $2h\equiv-1\pmod{2s+3}$ makes the step generate all vertices. A clique of size $s+1$ is independent in the complement cycle, so its successive gaps in step order are at least two and sum to $2s+3$. Exactly one gap is three and the others are two. Two steps give one backward step in the original order, so the clique forms a cyclic interval. The alternating quadruple prevents the smaller color class from being an interval, forcing its count at least one below $\binom{s+1}{2}$. The strict deficit carries back through every deletion.

For an interval of size $k$ with $s+1\le k$ and $k+s\le n$, every arc that crosses the complement between two interval vertices has length at least $n-(k-1)\ge s+1$. In forward interval coordinates, each difference $d$ from $1$ to $s$ contributes $k-d$ edges counted once by their lower offset. This gives $sk-\binom{s+1}{2}$, including for wrapping intervals. At sizes at most $s+1$, any two interval offsets differ by at most $s$, so the interval attains the clique bound. If the complement is the short interval, the equality of the two deficits transfers its optimality to the original interval at regular orders.

## Falsifier

A set with more edges than the proposed maximum, a listed maximizer with fewer edges, or an omitted set attaining the maximum would falsify the corresponding clause. A cyclic interval with fewer edges than the maximum would falsify interval attainment.

## Evidence

In Lean, `metricPower n s` joins distinct vertices at shorter cyclic separation at most $s$. `edgeCount n s U` counts unordered induced edges, and `IsCyclicInterval U` includes the empty set and consecutive sets in modular order. For $n\ge2$, `edgeCount_eq_card_graphPower_edgeSet` identifies `edgeCount` with `Nat.card` of the edge set induced in `graphPower (cycleGraph n) s`. It uses `metricPower_two_eq_graphPower` at $n=2$ and `metricPower_eq_graphPower` at $n\ge3$. [Lean source](../D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerClassification.lean)

For $s>0$ and $k\le n$, `maxEdgeCount_spec` gives the sharp upper bound and an attaining set in the metric power, including at $k=0$. With $m=\min(k,n-k)$, the value is $\binom{k}{2}$ for $n\le2s+1$. For $n>2s+1$, it is $sk-(sm-\binom m2)$ if $m\le s+1$ and $sk-\binom{s+1}{2}$ if $m>s+1$. Subtractions in these formulas are natural-number subtractions as in Lean. `isEdgeMaximizer_iff_edgeCount_eq_maxEdgeCount` identifies maximizers by equality with this value. [Lean source](../D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerClassification.lean)

For $n\ge2$ and $s>0$, `graphPower_isEdgeMaximizer_classification` compares the actual induced edge-set cardinality in `graphPower (cycleGraph n) s` with that of every set of the same size. It characterizes maximality both by equality with `maxEdgeCount` and by the following cases. Every set maximizes when $n\le2s+1$. At larger orders let $W$ be the smaller of $U$ and its complement, taking $U$ in a tie. If $|W|\le s+1$, maximality means $W$ is empty or has signed offsets. If $|W|>s+1$, maximality means $U$ is a cyclic interval. The metric theorem `isEdgeMaximizer_classification` gives the same cases for every $n$ at positive radius. [Lean source](../D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerClassification.lean)

For $s>0$, `edgeCount_eq_maxEdgeCount_of_isCyclicInterval` gives equality with the maximum for every cyclic interval, including a long interval with a short complement and the empty interval. The count bridge transfers this to the shortest-walk graph power when $n\ge2$. For $n\ge2s+3$ and $|W|=s+1$, `isEdgeMaximizer_iff_isCyclicInterval` also gives the interval criterion. Under $s>0$, $n\ge2s+3$, $k,n-k\ge s+1$, and $|U|=k$, `interior_edgeCount_classification` gives the bound $sk-\binom{s+1}{2}$ with equality precisely for intervals. For $s+1\le k$ and $k+s\le n$, `exists_interior_edgeCount_eq` gives a set of size $k$ attaining $sk-\binom{s+1}{2}$. [Lean source](../D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerClassification.lean)

For $s>0$, $n\ge2s+3$, $k,n-k\ge s+1$, and $|U|=k$, `edgeCount_le_interval_bound_sub_one` shows that a noninterval has at most $sk-\binom{s+1}{2}-1$ induced edges. [Lean source](../D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerReduction.lean)

For the signed-offset description, choose an anchor $a\in W$ and magnitude sets $P,Q\subseteq\{1,\ldots,s\}$ with $|P|+|Q|=|W|-1$. Then $W=\{a\}\cup\{a+p:p\in P\}\cup\{a-q:q\in Q\}$, with arithmetic modulo $n$. When $2s<n$, the two sets of shifted vertices are disjoint, and either sign can use the same magnitude. Same-sign pairs are within distance $s$. Each opposite-sign pair must satisfy $p+q\le s$ or $n-s\le p+q$. Lean stores the offsets in `Fin n` and applies these inequalities to their natural representatives. [Lean source](../D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerClassification.lean)

At $n=2s+2$ the missing edges form the antipodal matching, so a smaller side is a clique exactly when it contains at most one vertex from each antipodal pair. At size $s+1$ it must meet every pair. `isEdgeMaximizer_iff_antipodal_transversal` gives this middle-size equivalence, which includes Vasilev's six-vertex example. [Lean source](../D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerClassification.lean)

For the fifth power $C_n^5$ with $6\le k\le n-6$, the maximum number of induced edges is $5k-15$. At $n=12$ and $k=6$, a set maximizes exactly when it contains one vertex from each antipodal pair. For $n\ge13$ in this size range, exactly the cyclic intervals maximize. This is the radius-five specialization of `graphPower_isEdgeMaximizer_classification`, with the equality cases given by `isEdgeMaximizer_iff_antipodal_transversal` and `interior_edgeCount_classification`. [Lean source](../D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerClassification.lean) · [Issue #43575](https://github.com/the-omega-institute/trureturing/issues/43575)

## Triage

Theorem for arbitrary positive radius and all admissible sizes. The metric formulation also includes size zero and cycle orders below two. [Issue #43578](https://github.com/the-omega-institute/trureturing/issues/43578)

## ASSUMED-UNVERIFIED

The literature screen was bounded. Historical priority and exhaustive prior-art coverage remain unverified.
