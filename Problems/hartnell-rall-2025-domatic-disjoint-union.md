---
slug: hartnell-rall-2025-domatic-disjoint-union
bibkey: hartnellrall2025domaticgame
doi: 10.61091/ars165-03
url: https://arxiv.org/abs/2508.10754v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/DominatingSetAverage.dominating_map_iff
---

# Hartnell–Rall’s disjoint-union problem

## Problem

> Find an expression for $\operatorname{dom}_g(G_1\cup G_2)$ and
> $\operatorname{dom}'_g(G_1\cup G_2)$ in terms of
> $\operatorname{dom}_g(G_i)$ and $\operatorname{dom}'_g(G_i)$ for
> $i\in[2]$ when $G_1$ and $G_2$ are arbitrary vertex disjoint graphs.

The two values refer to Alice-start and Bob-start play. In both games,
Alice wins when the terminal coloring has every palette color in every
closed neighborhood. Either player on each turn permanently gives any
palette color to any uncolored vertex, with a single turn order across
the union. The game number is the greatest positive winning palette size.
A one-color win and the neighborhood cardinal bound ensure a maximum
for every nonempty finite simple graph.
[Preprint Problem 2](https://arxiv.org/pdf/2508.10754v1#page=11) ·
[Journal Problem 6.4](https://doi.org/10.61091/ars165-03)

## Motivation

The terminal condition requires each color class to be a dominating set.
For a disjoint union that condition is checked separately in each
component, though players may interleave their moves across components.
Isomorphism preserves ordinary closed-neighborhood domination, as recorded
by `dominating_map_iff`. The game adds the global turn order to the
terminal condition. The question asks if the two standalone values of each component suffice
to determine the effect of interleaving.

## Gap

For each fixed starter, a proposed formula can be any function
$\mathbb N^4\to\mathbb N$. Its inputs are the Alice-start and Bob-start
values of the first graph followed by those of the second. The claim
asserts that at least one starter admits such a function for all
pairs of nonempty finite simple graphs.

## Route

| Components | First pair | Second pair | Union pair |
| --- | --- | --- | --- |
| $K_2,K_3$ | $(1,2)$ | $(2,2)$ | $(2,1)$ |
| $K_2,K_{3,3}$ | $(1,2)$ | $(2,2)$ | $(1,2)$ |

Every pair is in Alice-then-Bob order. The proof makes direct use of
pairing strategies, a three-move backward-induction check after Alice's
first two turns on $K_{3,3}$, and a fixed-color Bob strategy that rules out
all palettes larger than two on that graph. A vertex of the separate edge
bounds either union value by two.

## Falsifier

The shared ordered input $(1,2,2,2)$ would force the Alice-start function
to take both values $2$ and $1$, and the Bob-start function to take both
values $1$ and $2$. Both contradictions already occur with connected
components.

## Evidence

The result has GID
`D5/S3/Combinatorics/Graph/DomaticGame/HartnellRallUnionRefutation.result`.
[Lean proof](../D5/S3/Combinatorics/Graph/DomaticGame/HartnellRallUnionRefutation.lean) ·
[Preregistration #45569](https://github.com/the-omega-institute/trureturing/issues/45569)

## Triage

### What the settlement shows

The four standalone values determine neither union coordinate. The
counterexamples apply even with both inputs connected. Their second
components have different orders, so the same collision leaves open
reconstruction when component orders are additional inputs.

### Published implications

Hartnell and Rall supply the standalone values in preprint Proposition 10
and Theorem 15 (journal Proposition 4.5 and Theorem 5.5). Their matching
and degree-one parity strategies are in preprint Lemma 3 and Proposition
4(ii)–(iii) (journal Lemma 3.2 and Proposition 3.3(ii)–(iii)).
At palette two with empty overlap, English and Swan's Lemma 4.4 (B2)
and Lemma 4.7 (A2) give the Bob-start loss and Alice-start win for the
triangle union. Lemma 4.4 (B1) and Lemma 4.7 (A1) give the Alice-start
loss and Bob-start win for the complete-bipartite union. Their Theorem
3.2 and Observation 3.3 establish palette monotonicity. These published results already imply the five witness pairs. The
finite certificates check the five pairs directly and the public
refutation derives both impossibility statements from their collision. [Hartnell–Rall](../Library/GraphGames/hartnellrall2025domaticgame.md) ·
[English–Swan](../Library/GraphGames/englishswan2026domatic.md)

Smirnov's §6 discusses the union problem and leaves its behavior open.
[Smirnov, §6](https://combinatorialpress.com/article/ars/volume-168/deletion-and-palette-size-in-the-domatic-number-game.pdf#page=7)

### Pending even-clique extension

Let $r\geq1$, let $H$ be a nonempty finite simple graph, and write
$(a,b)=(d_A(H),d_B(H))$. The proposed rule for $K_{2r}\sqcup H$ gives
$(\min(a,r+1),\min(b,r))$ when $|V(H)|$ is odd and
$(\min(a,r),\min(b,r+1))$ when $|V(H)|$ is even. The arbitrary-$H$
strategy and its infinite witness family await a Lean proof.

## ASSUMED-UNVERIFIED

The preregistered literature search found published implications of the
two collisions. Priority for an explicit statement of both negations
beyond that search remains unverified. [Preregistration #45569](https://github.com/the-omega-institute/trureturing/issues/45569)
