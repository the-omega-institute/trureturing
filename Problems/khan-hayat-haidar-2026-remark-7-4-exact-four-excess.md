---
slug: khan-hayat-haidar-2026-remark-7-4-exact-four-excess
bibkey: khanhayathaidar2026adjacencyjoins
doi: 10.48550/arXiv.2612.29991
url: https://arxiv.org/abs/2612.29991v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.adim_join_four_size
  - D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionMinimum.least_counterexample_order_four
---

# Exact four-adjacency excess in Remark 7.4

## Problem

Murad ul Islam Khan, Sakander Hayat and Ghulam Haidar, *The k-metric dimension of joins and lexicographic products of graphs*, arXiv:2612.29991v1, Remark 7.4, ask

> Determining the exact value of $E_4(s)$ remains open.

For each nonnegative integer $s$, §7 defines $E_4(s)$, when eligible graphs exist, as the supremum of $\operatorname{adim}_4(K_1+H)-\operatorname{adim}_4(H)$ over finite simple graphs $H$ of positive order with $\operatorname{adim}_4(H)\le s$ whose join with a single universal vertex has a 4-adjacency generator. Disconnected graphs are allowed. Adjacency distance is $0$ at equality, $1$ on edges and $2$ otherwise. A generator distinguishes each distinct pair in at least four of its vertices, and the dimension is the minimum cardinality, with infinity denoting infeasibility. Join feasibility gives finite, attained dimensions of both graphs and the base dimension is at most the join dimension. [Remark 7.4](https://arxiv.org/html/2612.29991v1#S7.Thmtheorem4) · [Definition of the supremum in §7](https://arxiv.org/html/2612.29991v1#S7) · [Graph and distance conventions in §2](https://arxiv.org/html/2612.29991v1#S2) · [Shared literature note](../Library/GraphMetrics/khanhayathaidar2026adjacencyjoins.md)

## Motivation

Theorem 7.2 supplies graphs $H_{4,r}$ with join dimension $3r+1$ and base dimension at most $2r$ for $r\ge4$. Remark 7.4 reports a search through order ten with excess at most three and equality first at order nine. The order bound in that search is on the graph itself, whereas $s$ bounds its minimum generator. [Theorem 7.2](https://arxiv.org/html/2612.29991v1#S7.Thmtheorem2) · [Remark 7.4](https://arxiv.org/html/2612.29991v1#S7.Thmtheorem4)

## Gap

For small budgets, a bound on the base dimension must first control the order of every eligible graph. At budget seven the order bound alone leaves an order-ten base whose join could require eleven vertices. The proof must exclude this case of excess four with a deletion argument. For large budgets, attainment needs the exact base dimension of the source family.

## Route

Label a base generator of size $t$ and encode its induced graph by the strict upper-triangle bits of its adjacency matrix. Represent each outside vertex by its neighborhood mask on the generator. For basis vertices $i,j$, the distinguisher mask is the XOR of their basis rows with both endpoint positions included. For a mixed pair, XOR the basis row and the outside mask and include the basis endpoint. Two outside masks must differ in at least four positions and are therefore distinct. The checker reflects these conditions into the graph-level generator condition. Join feasibility and positive order give a distinct old pair, hence $t\ge4$. The size-four check rules out $t=4$. A five-element generator allows zero outside vertices, a six-element generator at most one, and a seven-element generator at most three.

For $t=7$, the two full-range checks are `checkRange 7 4 0 (2 ^ edgeCount 7) = true` and `checkOrderTenRange 0 (2 ^ edgeCount 7) = true`. The first gives order at most ten. For order ten, the second checks three pairwise separated admissible outside masks and all eight assignments of their mutual edges. In a feasible join of an order-ten base encoded in this way, the union of the full distinguisher sets of size four omits some vertex. Erasing it preserves all fourfold distinctions, including for pairs involving the apex. The graph reconstruction puts the basis first, sorts the outside masks while transporting their edges, identifies the coded rows with the actual graph rows and transports the deletion back to the original join. Feasibility makes the full vertex set a generator, so all other cases use the join order as the upper bound.

For $s\ge8$, write $t$ for the actual base dimension. The repair theorem bounds the excess by $\max(4,1+\lfloor t/2\rfloor)\le 1+\lfloor s/2\rfloor$. Put $r=\lfloor s/2\rfloor$ and use the source graph $H_{4,r}$ on $r$ rows and three columns. Two vertices are adjacent exactly when their rows differ and their columns differ or are both zero, with the different-row requirement applying in both cases. The two nonzero columns give a base generator of size $2r$. The apex and each column-zero vertex have just four full distinguishers, namely the apex and that entire row. Thus the feasible join has dimension $3r+1$. The repair inequality for this join forces the base dimension to be $2r$, so the excess is $r+1$ at both budgets $2r$ and $2r+1$. [Source graph family](https://arxiv.org/html/2612.29991v1#S7.Thmtheorem2) · [Repair bound](../Blueprint/D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.md)

## Falsifier

A feasible positive-order graph below budget five, a feasible graph above the proposed excess at any budget, or a failure of the dimension pairs for the stated attaining graphs would defeat the corresponding clause. At budget seven, a compatible order-ten reconstruction with a feasible join in which the tight distinguisher sets cover every vertex would defeat the deletion certificate.

## Evidence

The small witnesses are specified by symmetric open-neighborhood row masks. Bit $j$ denotes adjacency to vertex $j$, with indexing from zero. The first $s$ vertices form a minimum base generator and the full join is a minimum join generator. In each case checked pairs with exactly four full distinguishers force all vertices of the displayed generator.

| Budget | Lean graph | Base order | Row masks | Base and join dimensions |
| --- | --- | --- | --- | --- |
| 5 | `witnessFive` | 5 | `12 24 17 3 6` | $(5,6)$ |
| 6 | `witnessSix` | 7 | `88 104 112 51 45 30 7` | $(6,8)$ |
| 7 | `witnessSeven` | 9 | `304 208 480 384 387 133 262 318 221` | $(7,10)$ |

The seven-basis census covers all $2^{21}=2{,}097{,}152$ labelled codes by 1,044 representatives. Inductive vertex augmentation extends smaller representatives by every new-vertex edge mask. Lean checks the range, injectivity and adjacency bits of each permutation witness. The basis permutation moves the corresponding coordinates of every outside mask, and the outside permutation carries the outside edge assignment and the tight-set test, with the apex fixed. Lean checks the coverage and the predicates with kernel-reduced certificates. The graph-level relabeling and deletion theorem turn these predicates into the unconditional `excessValues_isGreatest_seven` via `Census.card_outside_lt_four` and `Census.orderTen_deletion`. The original full-range checks occur locally in these graph-level proofs. [Exact proof record](https://github.com/the-omega-institute/trureturing/issues/46275#issuecomment-7907151375)

## Triage

The finite positive-order feasible class is nonempty exactly for $s\ge5$. Its attained maximum is $s-4$ for $5\le s\le7$ and $1+\lfloor s/2\rfloor$ for $s\ge8$. Below five there is no eligible graph and no attainer. The Lean totalization takes the supremum in $\mathbb N\cup\{\infty\}$, whose bottom is zero, giving $E_4(s)=0$ for these empty budgets.

In the compiled statement `E4_exact`, `E4Value` is the natural-valued formula above with truncated subtraction for $s\le7$. For every natural $s$ the theorem gives $E_4(s)$ equal to the cast of `E4Value s`, proves `(ExcessValues s).Nonempty ↔ 5 ≤ s`, and, for $s\ge5$, gives both `IsGreatest (ExcessValues s) (E4Value s : ℕ∞)` and `ExactValue s (E4Value s)`. Here `ExactValue` exhibits an eligible graph with join dimension equal to base dimension plus the stated excess and bounds every eligible graph by that same additive amount.

At $k=4$ the exact bound at a graph’s own base dimension $t$ gives $u\le t+1+\lfloor t/2\rfloor$ for its join dimension $u$, hence $2u\le3t+2$. The family $H_{4,r}$ attains equality for $t=2r$, so the optimal intercept at slope $3/2$ is $d_4=1$. The leading coefficient of $E_4(s)$ is $1/2$. At $k=5$ the earlier slope bound gives an admissible $d_5=4$, and the source family requires $d_5\ge1$. The optimal $d_5$ and the exact function $E_5$ are outside the scope of the four-adjacency formula. [Slope dossier](./khan-hayat-haidar-2026-remark-7-4-join-slopes.md) · [Source lower bound](https://arxiv.org/html/2612.29991v1#S7.Thmtheorem2)

For order at most ten, $t\le7$ gives excess at most three by the exact formula, and $t\ge8$ gives the same bound by $u\le |V(H)|+1$. At order at most eight, the exact formula for $t\le6$ and the order bound for $t\ge7$ give excess at most two. The order-nine witness thus establishes the reported first equality for excess three. The earlier least-order result for violating the additive four bound gives twelve, with $H_{4,4}$ showing excess five. Through order eleven, the only case left by these bounds for an excess of four has $t=8$ and $u=12$. This proof leaves its realizability undetermined. [Least-order dossier](./khan-hayat-haidar-2026-remark-7-4-least-counterexample-order.md)

## ASSUMED-UNVERIFIED

Publication priority outside the bounded search remains unverified. The issue records the v1 source and adjacent project reading, DataCite and Crossref checks, and rate limits on OpenAlex and Semantic Scholar citation lookups. [Issue and search scope](https://github.com/the-omega-institute/trureturing/issues/46275)
