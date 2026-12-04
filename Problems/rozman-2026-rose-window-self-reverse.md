---
slug: rozman-2026-rose-window-self-reverse
bibkey: rozman2026selfreverse
doi: null
url: https://arxiv.org/html/2612.00348v1#S5.SS3
triage: theorem
motivation_gids:
  - D5/S3/ConceptDynamics/GraphColoring/RoseWindow/RozmanSelfReverse.no_paper_self_reverse_labeling
---

# Self-reverse distance magic labelings of Rose window graphs

## Problem

In §5.3 of *Self-reverse distance magic labelings of tetravalent graphs*,
Ksenija Rozman gives a necessary congruence for family (iii), reports ordinary
nonexistence for $R_{24}(8,5)$, and poses this question.

> It remains open which of the other graphs satisfying the condition admit a (self-reverse) distance magic labeling.

For every natural number $m>0$ and $\varepsilon\in\{-1,1\}$, the graph
$R_{12m}(3m+2\varepsilon,3m-\varepsilon)$ admits no self-reverse distance magic
labeling. This settles the self-reverse part of the question. An ordinary
distance magic labeling requires $m\equiv 2\varepsilon\pmod{8}$.
[Rozman §5.3](https://arxiv.org/html/2612.00348v1#S5.SS3)

## Motivation

For a Rose window graph on $2n$ vertices, a distance magic labeling is
a bijection to $\{1-2n,3-2n,\ldots,2n-1\}$ with sum zero over each open
neighborhood. Self-reversibility requires the permutation induced by
negating the labels to preserve adjacency.
[Preregistration #38798](https://github.com/the-omega-institute/trureturing/issues/38798)

## Gap

Proposition 5.6 supplies the necessary gcd condition and §5.3 gives the
equivalent congruence. Rozman treats $R_{24}(8,5)$ by a separate exhaustive
search. An exclusion in the self-reverse case must handle all possible
sign permutations throughout the progressions $m=8k+2$ for $\varepsilon=1$
and $m=8k+6$ for $\varepsilon=-1$, with $k\geq0$.
[Proposition 5.6](https://arxiv.org/html/2612.00348v1#S5.Thmtheorem6) · [Preregistration #38798](https://github.com/the-omega-institute/trureturing/issues/38798)

## Route

Non-loop, distinct ports give integer neighborhood equations for periodic
odd rim and hub labels. Injectivity supplies distinct antipodal rim
labels. The resulting antipodal half-difference forces $q\equiv6\pmod{24}$
for $q=3\varepsilon m$, hence $m\equiv 2\varepsilon\pmod{8}$.

In the admissible congruence a graph isomorphism transports the labeling to
an odd cover of a Rose window with 24 cyclic indices. Label negation is
fixed-point-free, and the sign permutation is an involution obtained by
conjugating label negation by the label bijection. Adjacency preservation
places this involution in the graph automorphism group. Local walk
invariants bound the group and the cover actions give four conjugacy
representatives. Half-turn sign reversal forces three odd rim labels to
sum to zero. Each of the other three representatives forces packets whose
signed residue counts modulo 8, 16 and 32 conflict with a bijection onto
the full interval.

## Falsifier

For any $m>0$ and $\varepsilon\in\{-1,1\}$, a bijection to the full odd
interval that sums to zero on every open neighborhood and whose sign
permutation preserves adjacency would falsify the exclusion.

## Evidence

`Rozman.no_paper_self_reverse_labeling` quantifies over all positive
natural $m$, both signs and all label bijections.
`Rozman.paper_labeling_necessary_congruence` derives the congruence using
only bijectivity and the neighborhood sums. The four-slot audit has 83
pending targets across 19 source modules and zero validated registrations.
[Registration issue #39415](https://github.com/the-omega-institute/trureturing/issues/39415)

## Triage

**Proved.** The entire family lacks self-reverse labelings. Ordinary
distance magic labelings are excluded whenever $m\not\equiv 2\varepsilon\pmod{8}$.

**Reported in the paper.** Exhaustive search excludes even ordinary distance
magic labelings for $R_{24}(8,5)$. [Rozman §5.3](https://arxiv.org/html/2612.00348v1#S5.SS3)

**Open here.** Ordinary distance magic existence for the other graphs in
the admissible congruence and the broader classification in Problem 5.14.
[Rozman §5.3](https://arxiv.org/html/2612.00348v1#S5.SS3) · [Problem 5.14](https://arxiv.org/html/2612.00348v1#S5.Thmtheorem14)

## ASSUMED-UNVERIFIED

Chronology for unrecovered private work remains unverified. [Preregistration #38798](https://github.com/the-omega-institute/trureturing/issues/38798)
