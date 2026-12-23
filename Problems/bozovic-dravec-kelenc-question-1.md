---
slug: bozovic-dravec-kelenc-question-1
bibkey: bozovicdraveckelenc2026externally
doi: 10.48550/arXiv.2611.28073
url: https://arxiv.org/abs/2611.28073v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/IntervalGraphs/ExternallySupportedIndependence.solveMetered_exact
---

# Božović–Dravec–Kelenc Question 1

## Problem

> Is the ESI Set problem solvable in polynomial time on interval graphs?

[Question 1](https://arxiv.org/html/2611.28073v1#Thmquestion1) · [Preregistration #40119](https://github.com/the-omega-institute/trureturing/issues/40119)

## Motivation

The paper gives a linear-time algorithm for proper interval graphs.
Question 1 asks whether the whole interval class admits polynomial
decision time when containment is allowed.

## Gap

A correct decision algorithm must handle nested, coincident, touching
and point intervals and preserve vertex labels. Graph adjacency input
also needs a constructive interval representation.

## Route

For a fixed support set, delete its closed neighborhood and take every
isolated vertex of the induced residual graph. This is an externally
supported independent set. Conversely the complement of the closed
neighborhood of any externally supported independent set provides a
support set under which each original selected vertex is isolated.

Compress the labelled interval endpoints into even integer ranks
preserving order and equality. A maximal support component is covered
by selected intervals with input left and right endpoints.
Intervals avoiding it are strictly to its left or right. Isolation in
the resulting gaps is independent, giving an additive score. A
right-endpoint dynamic program computes one suffix score at each
coordinate between zero and four times the vertex count plus two.
Every transition chooses a feasible next component, adds the preceding
gap reward and reads the stored suffix optimum at the new right
endpoint. The last gap also allows an empty support union.

## Falsifier

A labelled closed interval representation and a threshold at which the
solver disagrees with the quantified ESI predicate would refute the
decision equivalence. Comparing closed intervals that touch tests the
strict gap condition. Comparing coincident labels tests the separation
of vertex identity from endpoint rank.

## Evidence

`IntervalESI.solve_exact` states that the executable score is attained
and is an upper bound for every externally supported independent set.
`IntervalESI.Representation.solveMetered_exact` proves exact threshold
equivalence and a quintic bound on the rank-access operation budget.
`polynomial_comparisons` adds a quadratic charge for repeated rank
computations. The representation hypothesis in
`solve_graph_threshold` transfers the result to adjacency input.
Booth–Lueker interval recognition and representation supply this
hypothesis externally.

The executable procedure returns the optimal cardinality, with an
attaining set certified by the proof. Its work bound uses the explicit
charged-operation model.

## Triage

### What the settlement shows

The decisive invariant is that after deleting the closed neighborhood
of the chosen support, the surviving intervals partition into strict
open gaps with no cross edges. The score is additive in those gaps.
`table_exact` proves both the universal bound and attainment for each
admissible suffix. `solve_exact` transfers them to every labelled
closed representation over a linearly ordered endpoint type. The
original proper-interval algorithm retains its linear-time bound.
Question 1 for the full interval class has an affirmative answer after
the external adjacency-to-representation conversion. The certificate
bounds charges and gives no tightness claim.

A separate mathematical algorithm gives $O(n^2)$ word time and
$O(n)$ working words for a represented graph and returns an attaining
set. With endpoint ranks $1,\ldots,p$, let $W(t,x)$ count the
isolates wholly inside gap $(t,x)$, and let $E(b)$ be the best score
after a support component ends at $b$. Set $E(0)=0$ and use
$-\infty$ for missing states. At each finite $x$, first compute
$F(x)=\max_{t<x}(E(t)+W(t,x))$, then compute $E(x)$ as the maximum
$F(a)$ over feasible spans $[a,x]$. The final gap uses $x=p+1$.
Processing $F(x)$ first allows point components.

For gap scores, admit each interval $u$ once when the sweep first
reaches $x>r_u$. For each intersecting distinct label $v$, update
the maximum admitted neighbor left rank $M_x(v)$, initially zero.
An admitted $v$ is isolated exactly for $M_x(v)\le t<l_v$.
Range increments and prefix sums give one gap-score column in
$O(n+p)$ time, with $O(n^2)$ total neighbor updates. For feasible
spans ending at $x$, descend over candidate starts and maintain the
union of intervals with right rank at most $x$ on a stack. A new
interval merges every top component it touches, leaving the stack in
strict order. A feasible span is the top component $[a,x]$ at
start $a$. Each interval enters or leaves the stack at most once
per fixed $x$. Since $p\le 2n$, the two sweeps and recurrence cost
$O(n^2)$ time. Predecessors recover the selected spans, after which
pairwise intersection tests recover their residual isolates in
$O(n^2)$ time. This algorithm and its witness recovery are
mathematical results separate from the executable Lean construction.

## ASSUMED-UNVERIFIED

The external representation algorithm and the separate quadratic sweep
have no Lean verification in this development. The charged Lean bounds
do not certify wall-clock or bit-machine complexity. Historical
priority beyond the supplied literature checks remains unverified.

All 20 four-slot Reg bindings remain outstanding. [Issue #40130](https://github.com/the-omega-institute/trureturing/issues/40130)

- `IntervalESI` (8) — `isolated_residual_isESI`, `esi_subset_residual_isolates`, `esi_threshold_iff`, `compress_meets`, `compress_graph`, `solve_threshold`, `solve_graph_threshold`, `solve_exact`.
- `IntervalESI.Representation` (12) — `avoids_cover_iff`, `feasible_endpoints`, `first_component`, `score_split`, `score_empty`, `table_exact`, `optimum_exact`, `optimum_threshold`, `tableMetered_value`, `polynomial_work`, `solveMetered_exact`, `polynomial_comparisons`.
