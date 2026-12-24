---
slug: lv-wu-2015-total-domination-conjecture-2
bibkey: lvwu2018totaldomination
doi: 10.1007/s10255-018-0792-4
url: https://arxiv.org/abs/1503.04939
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/SubQuorum/C4RepresentativeBounds.pair_packing
---

# Lv–Wu Conjecture 2 on total [1,2]-domination

## Problem

In arXiv:1503.04939v1 §5, printed page 15, Lv and Wu ask

> Conjecture 2. For any 4-regular graph $G$ of order $n$, $\gamma_{t[1,2]}(G)<n$.

The paper considers finite undirected simple graphs. For every vertex
$v\in V(G)$, including vertices in $S$, a total $[1,2]$-set $S$ must satisfy
$1\le |N_G(v)\cap S|\le2$ with the open neighborhood. The parameter is
the minimum cardinality of such a set and is $+\infty$ when none exists.
Thus the universal claim requires a set of size strictly smaller than
$n$ on every 4-regular graph. Finite graphs on $\operatorname{Fin}(n)$
range over all orders up to relabeling.
[Source definition](https://arxiv.org/pdf/1503.04939v1#page=2) ·
[Conjecture](https://arxiv.org/pdf/1503.04939v1#page=15)

## Motivation

The paper relates the cubic and quartic questions to graph partitions
and regular factors. Pair packing and common-neighbor incidence
counting give a complementary obstruction to the existence of a
total set in regular graphs.

## Gap

The conjecture supplies a strict order bound without any further graph
hypothesis. Establishing a finite connected four-regular graph admitting
no total $[1,2]$-set settles the claim. The bounded literature screen
in the source note did not find an exact settlement.

## Route

Use vertices $u,v,c_1,c_2,c_3,a_1,a_2,a_3,b_1,b_2,b_3$ with edges
$uv,uc_i,vc_i,c_ia_i,c_ib_i,a_ib_i$ for each $i$, and
$a_ia_j,b_ib_j$ for $i<j$. Each of the eleven vertices has degree four.
Every distinct pair has a common open neighbor, which also gives
connectivity.

For a proposed total set $S$, let $r_x=|N_G(x)\cap S|$ and $s=|S|$.
In a $d$-regular graph $\sum_x r_x=ds$. Count ordered distinct pairs
of selected neighbors at each vertex to get
$\sum_x r_x(r_x-1)=\sum_{p\in S}\sum_{q\in S\setminus\{p\}}
|N_G(p)\cap N_G(q)|$. The common-neighbor property gives a lower
bound $s(s-1)$. Because $r_x$ is one or two, the total identity gives
$s(s-1)+2n\le 2ds$. Completing the square gives
$8n\le(2d+1)^2$. The witness has $n=11$, $d=4$, and would require
$88\le81$.

## Falsifier

A valid total $[1,2]$-set on the stated graph would contradict the
exclusion. Any degree other than four or distinct pair without a
common open neighbor would invalidate the corresponding proof step.

## Evidence

The exact claim is a Prop, and the theorem has type its literal negation.
The shared proof uses the finite common-neighbor witness in the live
ordered-pair double count and order bound. Its axiom closure is
`propext`, `Classical.choice`, and `Quot.sound`.
The GPT Pro proposal and reported preliminary enumeration preceded the
public prospective Tier 1 issue #45881 (19 December 2026, 23:16:09Z),
which preceded the first Codex Lean source. Duplicate issue #45882 is
closed. [Lean source](../D5/S3/Combinatorics/Graph/Domination/LvWuTotalDominationRefutation.lean) ·
[Preregistration and proof](https://github.com/the-omega-institute/trureturing/issues/45881#issuecomment-7876641681)

## Triage

The counterexample shows the obstruction even under connectedness.
The general proved bound applies when each distinct pair in the
selected set has a common open neighbor. It yields nonexistence if
the entire graph has that property and $8n>(2d+1)^2$.
The argument leaves cubic graphs, special quartic classes and
the minimum possible witness order for further investigation.
Conjecture 2 occurs in the paper's further-research section and the
counterexample does not affect the preceding proved bounds.

## ASSUMED-UNVERIFIED

Publication priority and minimal witness order remain unverified.
The exact journal-page locator is attributed to GPT Pro. The arXiv v1
wording and journal metadata are directly checked.
[Source note](../Library/Combinatorics/lvwu2018totaldomination.md)
