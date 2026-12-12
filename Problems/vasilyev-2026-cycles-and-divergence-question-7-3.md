---
slug: vasilyev-2026-cycles-and-divergence-question-7-3
bibkey: vasilyev2026upordown
doi: null
url: https://arxiv.org/html/2611.20344v2#S7.Thmtheorem7
triage: theorem
motivation_gids:
  - D5/S1/Dynamics/Recurrence/VasilyevCyclesAndDivergence.vasilyev_question73
---

# Vasilyev’s Question 7.3 on cycles and divergence

## Problem

Oleg Vasilyev, *Up or down at every integer: Collatz-type maps of arbitrary sets and the up-down graph*, arXiv:2611.20344v2, §7, Question 7.3.

> Is there a map with infinitely many cycles and a divergent orbit (Theorem 4.4)?

The parenthetical refers to the item labeled Remark 4.4 in the paper.

For a subset $S$ of the positive integers, Definition 1.1 sets $T_S(x)=\lceil3x/2\rceil$ when $x\in S$ and $T_S(x)=\lceil x/2\rceil$ otherwise. The question asks for one set $S$ for which $T_S$ has infinitely many distinct cycles and an orbit that tends to infinity. [Question 7.3](https://arxiv.org/html/2611.20344v2#S7.Thmtheorem3) · [Definition 1.1](https://arxiv.org/html/2611.20344v2#S1.Thmtheorem1)

## Motivation

Theorem 4.1(b) gives a cycle with each prescribed least vertex across the family of maps. For least vertices at least 2, it gives a single up run. Remark 4.4 describes coexistence with any finite number of cycles. [Theorem 4.1](https://arxiv.org/html/2611.20344v2#S4.Thmtheorem1) · [Remark 4.4](https://arxiv.org/html/2611.20344v2#S4.Thmtheorem4)

## Gap

The choices of up and down steps for infinitely many cycles and the divergent orbit must be compatible at every vertex.

## Route

An upper convergent to $\log(3/2)/\log 2$ simultaneously gives a closed interval of candidate return starts and bounds the number of starts whose walks can meet the all-up orbit of $1$. A finite count leaves a return avoiding that orbit at every threshold. Shorten these returns to cycles, choose successive cycles with separated vertex sets, and let $S$ contain the all-up orbit and the up sources of those cycles.

## Falsifier

A discrepancy in the interpretation of either ceiling, the distinct-cycle criterion, or the simultaneous set membership for the selected steps would invalidate the correspondence. The finite counting comparison must account for both endpoints of the real windows and the remaining down length equal to the full down run.

## Evidence

The settling declaration is `D5/S1/Dynamics/Recurrence/VasilyevCyclesAndDivergence.vasilyev_question73`. It states existence of a single subset of the positive integers using `Tendsto` for the orbit from $1$ and the infinite image of the positive periodic points under `Function.periodicOrbit` for distinct cycles. Its axiom closure is `propext`, `Classical.choice` and `Quot.sound`. [Preregistered question](https://github.com/the-omega-institute/trureturing/issues/42673)

## Triage

The theorem answers Question 7.3 affirmatively. Remark 4.4 places finitely many disjoint cycles below a cutoff and places the other chosen chains above it, with a separate treatment of the orbit of $1$. Here the finite exclusion count gives a return above every prescribed threshold whose entire walk avoids the all-up orbit of $1$. Shortening the returns gives cycles with compatible step choices, and choosing each new cycle above all earlier vertices makes the cycles pairwise disjoint. One set $S$ then consists of the all-up orbit of $1$ and the up sources of all the selected cycles. This realizes infinitely many cycles and preserves divergence from $1$.

## ASSUMED-UNVERIFIED

Exhaustive literature priority remains unverified.
