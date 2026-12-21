---
slug: banerjee-geetha-somasundaram-2026-odd-lexicographic-cycle
bibkey: banerjee2026oddlex
doi: 10.48550/arXiv.2612.24520
url: https://arxiv.org/abs/2612.24520v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/EdgeColouring/OddLexCycle/Threshold.lex_odd_cycle_registered
---

# Banerjee–Geetha–Somasundaram odd lexicographic cycle question

## Problem

Section 7 of *Adjacent vertex distinguishing total coloring of certain classes of lexicographic and Indu–Bala products*, arXiv:2612.24520v1, asks:

> In Section 4, we investigated χ''ₐ(Cₙ ◦ G) and χ''ₐ(G ◦ Cₙ) for even integers n ≥ 3 for certain classes of graphs G. It would be interesting to determine the same for odd integers n ≥ 3.

This dossier settles the G ◦ Cₙ direction under the bipartite-base scope of Theorem 4.3. The finite simple base is nonempty, n is odd, and n ≥ 3. If the base has an edge, the least palette size is n·Δ(G)+4. If the base is edgeless, the least palette size is 5 for n=3 and 4 for odd n≥5. [Section 7](https://arxiv.org/html/2612.24520v1#S7) · [Preregistration #45930](https://github.com/the-omega-institute/trureturing/issues/45930)

## Motivation

Theorem 4.3 proves the even-cycle upper bound for bipartite bases using a base edge coloring and disjoint palettes. Its sufficient equality hypothesis is two adjacent maximum-degree base vertices. Odd cycles require a four-color cycle template and a matching diagonal replacement. The triangle boundary has a separate five-color witness and a four-color obstruction.

## Gap

The source asks for odd cycle lengths and does not state an exact theorem for arbitrary finite bipartite bases. The registered target keeps the paper's product order and AVD-total definitions while making the base and edgeless boundary explicit. The reverse product order remains a separate question. Priority beyond the checked arXiv version, the cited predecessor, and the bounded repository search is unverified.

## Route

The Lean proof uses native `SimpleGraph` vertex and line-graph colorings. A zero-one adjacency matrix with identity-block padding is decomposed by `Matrix.RegularPadding.exists_projected_matchings`, giving the needed base edge coloring. For n=2k+3, the four-color cycle sequences are (2,4,1,(2,1)^k), (1,2,3,(4,3)^k), and (4,3,4,(1,2)^k). The product uses cyclic addition and replaces the distinguished matching diagonal by the missing cycle color. The proof checks all proper-total conflicts and all four incident-color slices.

## Falsifier

An AVD total coloring of an edged base product with fewer than n·Δ(G)+4 colors contradicts the lower-bound theorem. A four-color AVD total coloring of the edgeless triangle contradicts the triangle palette obstruction. A violation of properness or of the adjacent color-set inequality in the exhibited witnesses would invalidate the corresponding upper-bound argument.

## Evidence

The exact theorem is `D5/S3/Combinatorics/Graph/EdgeColouring/OddLexCycle/Threshold.lex_odd_cycle_registered`. Its compiled type is

```lean
{V : Type u} → [Fintype V] → [DecidableEq V] → [Nonempty V] →
(G : SimpleGraph V) → [DecidableRel G.Adj] → G.IsBipartite →
(n q : ℕ) → 3 ≤ n → Odd n →
AVDColorable (lex G (SimpleGraph.cycleGraph n)) q ↔
  (if G.maxDegree = 0 then if n = 3 then 5 else 4 else n * G.maxDegree + 4) ≤ q
```

The degree formula is `D5/S3/Combinatorics/Graph/EdgeColouring/OddLexCycle/Threshold.lex_cycle_maxDegree_of_three_le` for every nonempty finite simple base and every n ≥ 3. The positive-degree threshold therefore also equals Δ(G ◦ Cₙ)+2.

## Triage

### What the settlement shows

The mechanism is the combination of a matching decomposition of the base, a cyclic addition table, and a four-color odd-cycle template. The lower bound is sharp for every edged bipartite base, including disconnected and unbalanced bases. The edgeless branch is a disjoint-cycle reduction, with the triangle requiring one additional color. The result extends the even-cycle construction's palette mechanism to all odd n≥3 within the G ◦ Cₙ direction. It does not settle Cₙ ◦ G or any broader non-bipartite base class.

The paper's Theorem 4.3 and Section 7 question are the affected source statements. The even-cycle result remains a separate result, and the reverse-order odd question lies outside this settlement.

## ASSUMED-UNVERIFIED

Priority beyond the pinned preprint, its September predecessor, the Tian–Wang and Baril–Kheddouci–Togni comparisons, and the bounded literature screen is unverified. The Tian–Wang comparison uses the account in §1.2 of the pinned preprint.
