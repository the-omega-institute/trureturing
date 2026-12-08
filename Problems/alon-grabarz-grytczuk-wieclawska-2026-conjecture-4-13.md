---
slug: alon-grabarz-grytczuk-wieclawska-2026-conjecture-4-13
bibkey: alonetal2026fairnecklaces
doi: null
url: https://arxiv.org/abs/2612.09956v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/FairDivision/AnholcerC5Refutation.result
---

# Alon–Grabarz–Grytczuk–Więcławska Conjecture 4.13

## Problem

Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk and Marta Więcławska, *Fair splitting of necklaces with valued beads*, arXiv:2612.09956v1, §4.7, p. 16, Conjecture 4.13.

> For every necklace N with k colours, each occurring an even number of times, the flip graph Gₖ₊₁(N) contains a walk from some fair bisection to its complement.

For arbitrary natural numbers $n,k$, take a colour map $c$ from the $n$ linearly ordered positions to the $k$ colours. Each fibre of $c$ has even size. A vertex consists of a subset $A$ of the positions whose intersection with each colour fibre has the same size as the intersection of its complement with that fibre, with at most $k+1$ changes of membership between consecutive positions. Two vertices are adjacent precisely when one removes a member of $A$ and inserts a nonmember of the same colour. The assertion is that some vertex $A$ has a finite walk to its complement in this graph. Every vertex along the walk meets the balance and cut conditions. The walk can reuse beads in its exchanges. At $n=0$ the unique vertex has a walk of length zero to itself. [Version 1 primary text](https://arxiv.org/pdf/2612.09956v1#page=16) · [Library note](../Library/Words/alonetal2026fairnecklaces.md)

## Motivation

The frozen five-cycle fair-division result studies what can be guaranteed by a fixed allocation word across profiles. For necklaces, the object chosen independently of the valuation is a walk through balanced allocation words. The source's Proposition 4.12 uses the change in sign of the value difference along this walk to find a fair envy-free-up-to-one-bead bisection for every nonnegative valuation. [Proposition 4.12](https://arxiv.org/pdf/2612.09956v1#page=15)

## Gap

An individual fair bisection within budget gives a vertex. A walk to its complementary bisection requires that a whole connected component be fixed by exchanging the two shares. Section 4.7 records experimental instances of this property. The preregistration identifies the exact maximum-cut witness and bounds the literature search for an exact resolution. [Preregistration #41764](https://github.com/the-omega-institute/trureturing/issues/41764)

## Route

If $n\le k+2$, the cut bound holds for each assignment because cuts occur only between consecutive positions. Fair completions of the empty partial assignment exist and are connected by same-colour exchanges.

For $n>k+2$, put $q=n-k-2$. Take the poset of nonempty consistent signed subsets of the bead positions. Let $a(x)$ be the number of runs of the signs already specified by $x$ after toggling at odd original indices. The number of cuts in any completion of $x$ is at most $n-a(x)$, attained by filling the transformed gaps without adding runs. Under extension, $a$ is nondecreasing, and equal run counts force the same first transformed sign.

Assume no fair bounded component is fixed by complement. Choose opposite signs for each pair of complementary components. Assign a signed label to each nonempty partial word using three magnitude ranges.

1. If some full completion exceeds $k+1$ cuts, then $a(x)\le q$ by the exact maximum. Use magnitude $a(x)$ and the first transformed sign.
2. If every full completion is within budget and a prescribed sign exceeds half of a colour's count, use the least overfilled colour in magnitudes $q+1$ through $q+k$ and its overfilled sign.
3. Otherwise fair completions exist. Any two are connected by same-colour exchanges among unassigned beads, and every intermediate completion is within budget. Use magnitude $q+k+1=n-1$ and the sign of that component.

Negation of the partial word preserves magnitude and reverses sign. For comparable words, matching magnitudes force matching signs. In the first range, use equality of run counts. In the second, the overfilled sign persists and an overfill on both sides of the same colour is impossible. In the third, a completion of the larger word also completes the smaller one. The octahedral Tucker lemma then contradicts the label assignment. Its parity proof counts incidences between full north chains and positively alternating missing-rank faces. Interior faces contribute evenly and the equator gives the lower-dimensional count, with a single alternating chain in dimension one.

## Falsifier

A finite necklace with even colour multiplicities gives a counterexample if every connected component of its complete $G_{k+1}(N)$ is paired with a distinct component under complementation. A complete finite certificate would enumerate all cut-bounded fair assignments and all same-colour exchanges between them. For the proposed proof, failure of the maximum-cut bound or its attainment on any nonempty partial word would invalidate the first label range.

## Evidence

- `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.maximum_cut_nonempty_support` supplies the exact bound and its attainment. The monotone run count and equality rule compare the first-range labels.
- `D5/S3/Combinatorics/FairDivision/Necklace/FairCompletions.nonempty_completion_iff` and `D5/S3/Combinatorics/FairDivision/Necklace/FairCompletions.reachable` give feasibility and connectivity for the third range. The two ordered-list bridges carry the bound and the attaining witness to assignments.
- `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainLabels.successful_deletion_count_odd_iff` and `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.card_completions` supply the two counts. `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.exists_complementary_pair` gives the contradiction.
- The endpoint selector is `D5/S3/Combinatorics/FairDivision/Necklace/NecklaceFlipWalk.exists_fair_flip_walk`. It asserts the existence of a vertex and the nonemptiness of the walk type with the required endpoints.

The endpoint complement readout, `complement A` in `exists_fair_flip_walk`, has a validated Reg binding. The 51 supporting audits remain pending. [Supporting audits #41828](https://github.com/the-omega-institute/trureturing/issues/41828)

## Triage

This is a first-tier named external conjecture.

### What the settlement shows

The three label ranges combine the cut obstruction, the colour quotas and the connected component of the completions. The route treats every finite open necklace with the prescribed even colour counts, including zero-size fibres. The saved proof checks the valuation-independent walk. Proposition 4.12 gives the corresponding valuation-wise EF1 consequence in the source. Question 4.11 on flipping sequences remains a separate question. [Section 4.7](https://arxiv.org/pdf/2612.09956v1#page=15)

## ASSUMED-UNVERIFIED

Worldwide priority and any source revisions beyond v1 remain unverified. The canonical declarations and their Scribe bindings await verification against the canonical compiled artifacts.
