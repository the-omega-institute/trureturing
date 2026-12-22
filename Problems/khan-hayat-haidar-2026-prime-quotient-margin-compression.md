---
slug: khan-hayat-haidar-2026-prime-quotient-margin-compression
bibkey: khanhayathaidar2026adjacencyjoins
doi: 10.48550/arXiv.2612.29991
url: https://arxiv.org/abs/2612.29991v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Distances/RootedProductAdjacencyTable.adjacencyEntry
---

# All-k margin compression at prime quotients

## Problem

Section 9 asks whether the factor $(k+1)^{2\operatorname{mw}(\Gamma)}$ in Remark 6.4 can be reduced. Let $k\ge1$ and let $\Gamma$ be a substitution of finite nonempty simple graphs $H_u$ into the vertices of a finite simple quotient $G$. Apply Theorem 5.3(b) and Corollary 5.4 to the whole adjacency table, with target margins $0\le A,B\le k$. For the metric optimum, Theorem 5.3(a) requires a connected quotient with at least two vertices. The intended algorithmic application is at prime nodes, with $r\ge4$ quotient vertices. [Question](https://arxiv.org/html/2612.29991v1#S9.SSx1.p1.1) · [Theorem 5.3](https://arxiv.org/html/2612.29991v1#S5.Thmtheorem3) · [Corollary 5.4](https://arxiv.org/html/2612.29991v1#S5.Thmtheorem4) · [Issue #46399](https://github.com/the-omega-institute/trureturing/issues/46399)

## Motivation

In the substitution $P_4(K_2,K_1,K_2,K_1)$, number the quotient vertices $0,1,2,3$ in path order. At $k=2$ each edge factor must select both vertices. Its entry is 2 for $a\le1$ and $b\le2$, and infinity otherwise. Write $s_1,s_3$ for the two singleton bits. In the zero-target adjacency program the surviving pair tests are $b_0+b_2+s_3\ge2$ and $a_2+s_1+s_3\ge2$. The second forces a singleton selection and choosing only vertex 3 suffices, so the entry is 5. The reduced metric program has only $b_0+b_2+s_3\ge2$, so $b_0=b_2=1$ and both singleton bits zero give the optimum 4. The published transfer yields these same graph optima.

## Gap

Corollary 5.4 deletes every inequality with a size term from a nonsingleton factor, caps both margins at $k$, and replaces the nonsingleton sizes in the objective by child table entries. Remark 6.4 still enumerates both margins at each nonsingleton child. A surviving pair can constrain a margin through a second nonsingleton child or through a fixed singleton bit. The reduction needs to distinguish these two ways a margin occurs.

## Route

Fix the $t$ singleton bits. The two margins of a nonsingleton are the selected counts outside the open neighborhood and inside the closed neighborhood, each required at every target vertex. In the adjacency pair test use the outside margin on edges and the inside margin on nonedges. In the metric pair test use the outside margin at quotient distance one, the inside margin at distance two, and endpoint sizes at distance at least three. For each pair the offset is the sum of singleton bits at the remaining third vertices that distinguish the endpoints. The adjacency wall tests add the singleton bits outside the closed quotient neighborhood to the outside margin and the bits in the open quotient neighborhood to the inside margin. The metric program has pair tests alone.

If two surviving pairs $uv$ and $uw$ couple nonsingletons at $u$, then $w$ cannot distinguish $u,v$ and $v$ cannot distinguish $u,w$. Symmetry equates the adjacency types of both pairs, using equality of distances to infer equal adjacency in the metric case. Distant metric pairs touching a nonsingleton were already deleted. Thus every coupled constraint at $u$ uses the same margin. When there is no coupling either margin can be chosen.

After the singleton bits are fixed, each mixed pair and each retained nonsingleton wall test gives a lower bound on one margin. Enumerate one coordinate per nonsingleton and set the other to the maximum of zero and its unary lower bounds. Keep the tests involving only singleton bits, including the distant metric pairs that survive. Projecting a feasible assignment and extending it this way preserves feasibility and only decreases child table costs. Every feasible normalized assignment extends to a feasible original assignment with that same cost. This gives equivalence at every finite budget and equality of the extended-natural optima, including infinity.

## Falsifier

A child incident to surviving couplings that use different margins, a lost singleton-only test, or a mismatch at any budget would falsify the respective claim.

## Evidence

| Clause | Lean declaration in `PrimeQuotientMarginCompression` |
| --- | --- |
| Coupled pairs agree on one coordinate | `sameSign` |
| Distant metric deletion and the remaining endpoint cases | `far_metric_deleted`, `metric_distance_cases`, `metric_pairLhs_eq` |
| Adjacency and metric third-vertex tests and adjacency walls | `adjacency_third_iff`, `metric_third_iff`, `wallMember_iff` |
| Extension stays within the unary bounds and preserves feasibility | `unaryBound_le_k`, `unaryBound_le_of_feasible`, `extend_project_feasible` |
| The all-singleton tests and one assignment per fixed mask | `singleton_only_feasible_iff`, `no_nontrivial_candidate_count` |
| All finite budgets with the existing child table | `adjacency_budget_iff`, `metric_budget_iff` |
| Both reduced optima including infinity | `adjacency_optimum_eq`, `metric_optimum_eq` |
| Exact fixed-mask and total candidate counts, and the bound for positive $k$ | `fixed_mask_candidate_count`, `candidate_count`, `candidate_count_le` |

The reduced programs represent the constraints of Corollary 5.4 using the existing Definition 3.1 child table and singleton cost bits. The identification with graph objectives applies the published Theorem 5.3 and Corollary 5.4 as external results, after minimizing over all masks. [Lean source](../D5/S3/Combinatorics/Graph/Distances/PrimeQuotientMarginCompression.lean) · [Blueprint](../Blueprint/D5/S3/Combinatorics/Graph/Distances/PrimeQuotientMarginCompression.md)

## Triage

Tier 1, the running-time question in §9 for arbitrary prime quotients. Remark 6.4 cites Belmonte, Fomin, Golovach and Ramanujan for the ordinary metric case $k=1$. The margin reduction applies at every $k\ge1$ in the source model. [Prior algorithm](https://arxiv.org/html/1602.02610#S4) · [Remark 6.4](https://arxiv.org/html/2612.29991v1#S6.Thmtheorem4)

### What the settlement shows

For each fixed target there are exactly $2^t(k+1)^{r-t}$ assignments before feasibility filtering, at most $(k+1)^r$. For each fixed mask there are $(k+1)^{r-t}$ assignments, including one when every factor is a singleton. The normalization uses only the quotient pair and wall relations and also works for nonprime quotients in the same source scope. [Cardinality bound](../Blueprint/D5/S3/Combinatorics/Graph/Distances/PrimeQuotientMarginCompression.md)

In the word-RAM model of Remark 6.4, a scan of the $O(r^2)$ pairs against all $r$ third vertices, with $O(r^2)$ wall work, suffices to identify retained constraints and compute their singleton offsets. Accumulate all unary bounds and check the extension and its child costs within the same $O(r^3)$ operations per candidate. Metric distance preprocessing takes $O(r^3)$ and is absorbed by the at-least-one candidate for a fixed target. Over $(k+1)^2$ adjacency targets and one metric evaluation at a prime root, the conservative prime-node bound is $O(r^3(k+1)^{r+2})$. The model assumes the source's modular decomposition, $\Theta(\log n)$-bit words, $1\le k\le n$, constant-time access to addressable child and target tables, and an infinity flag. Candidate vectors can be enumerated with digit arrays without storing the candidate count in a word. Finite costs add to at most $n$ because the factors are disjoint.

For $n$ vertices, $m$ edges and modular width $w\ge4$, summing over at most $(n-1)/3$ prime nodes and using the source's $O(n+m+wn)$ quotient construction and $O(nk^2)$ leaf, series and parallel work gives $O(n+m+nk^2+n w^3(k+1)^{w+2})$. The exponent $w+2$ improves on $2w$. Without prime nodes the source's $O(n+m+nk^2)$ count applies. These are analytic operation counts under the cited assumptions. The Lean result certifies the reduced optimizer equalities and enumeration cardinalities. [Remark 6.4](https://arxiv.org/html/2612.29991v1#S6.Thmtheorem4)

The source-bound registrations cover both finite-budget equivalences, both optimum equalities, the exact candidate count and its positive-$k$ bound. The §3.9 audit remains open for the following public support theorems. Each requires its own source-bound readout, whole-family variation and sensitivity, actual observational dependence, and a validated binding certificate. [Issue #46399](https://github.com/the-omega-institute/trureturing/issues/46399)

- Couplings and source tests: `sameSign`, `far_metric_deleted`, `metric_distance_cases`, `adjacency_third_iff`, `metric_third_iff`, `wallMember_iff`, `metric_pairLhs_eq`, and `metric_feasible_iff`.
- Normalization: `unaryBound_le_k`, `project_extend`, `unaryBound_le_of_feasible`, `feasible_of_active_eq_and_unary`, `extend_project_feasible`, `singleton_only_feasible_iff`, and `extend_project_cost_le`.
- Abstract optimization, counts and child tables: `budget_iff`, `optimum_eq`, `fixed_mask_candidate_count`, `no_nontrivial_candidate_count`, `adjacencyEntry_mono`, `finite_adjacencyEntry_le_order`, and `nontrivial_adjacencyEntry_ge_k`.

## ASSUMED-UNVERIFIED

Publication priority beyond the literature and repository search recorded in the issue remains unverified. An executable word-RAM implementation and a certified runtime analysis remain open. [Issue #46399](https://github.com/the-omega-institute/trureturing/issues/46399)
