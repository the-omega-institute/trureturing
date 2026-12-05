---
slug: vasilyev-2026-random-divergence-question-7-8
bibkey: vasilyev2026upordown
doi: null
url: https://arxiv.org/html/2611.20344v2#S7.Thmtheorem8
triage: theorem
motivation_gids:
  - D5/S1/Dynamics/Recurrence/VasilyevRandomDivergence.result
---

# Vasilyev's Question 7.8 on random divergent orbits

## Problem

Oleg Vasilyev, *Up or down at every integer: Collatz-type maps of arbitrary sets and the up-down graph*, arXiv:2611.20344v2, §7, Question 7.8.

> For the random sets of Proposition 3.9(b) with $p > \log_3 2$, does $T_S$ almost surely have a divergent orbit?

Under Proposition 3.9(b), each positive integer lies in $S$ independently with probability $p\in(0,1)$. The map $T_S$ sends $x$ to $\lceil 3x/2\rceil$ if $x\in S$ and to $\lceil x/2\rceil$ otherwise. The question asks whether the probability that some positive start has an orbit tending to infinity is one for every $\log_3 2<p<1$. [Published question](https://arxiv.org/html/2611.20344v2#S7.Thmtheorem8) · [Tier 1 preregistration](https://github.com/the-omega-institute/trureturing/issues/38508)

## Motivation

Proposition 3.9(b) gives almost-sure boundedness for $p<\log_3 2$. Above that threshold the logarithmic increments of the independent-step model have positive mean. [Proposition 3.9(b)](https://arxiv.org/html/2611.20344v2#S3.Thmtheorem9)

## Gap

An orbit in the site model uses the same label whenever it visits a vertex again. Positive log drift of independent steps must be combined with control of first repeats and a transfer to the site law.

## Route

For a block of length $n$ with $a$ up steps and initial vertex $y$, its endpoint $y'$ satisfies $2^n y'=3^a y+R$ with $0\le R\le 3^n-2^n$. A nonempty return requires $3^a<2^n$ and $y<3^n$. First-repeat words test distinct vertices, which gives their site and time cylinders equal probability. A contracting exponential moment bounds failure of a growing lower envelope. On that envelope a return needs a block whose minimum length grows with the start and the block position. Summing the bounds gives a repeat probability tending to zero as the start grows. An orbit of distinct natural numbers tends to infinity. The event that some start diverges contains the divergence event from every deterministic start, so it has probability one.

## Falsifier

A mismatch in the ceiling map, independent site law, first-repeat cylinder identity, or the fixed-parameter limit would invalidate the correspondence. A failure of the return constraint or the countable probability bound would invalidate the route.

## Evidence

`D5/S1/Dynamics/Recurrence/VasilyevRandomDivergence.result` proves the probability-one existence statement on the positive subtype with the Bernoulli product law. `D5/S1/Dynamics/Recurrence/VasilyevRandomDivergence.divergence_probability_tendsto_one` fixes $p$ and takes the limit along deterministic starts $x+1$. Both declarations use `Classical.choice`, `Quot.sound` and `propext`. [Verified source locator](../Library/Asymptotics/vasilyev2026upordown.md)

## Triage

### What the settlement shows

The settling declaration answers Question 7.8 affirmatively and includes the all-up endpoint $p=1$. The fixed-start limit gives arbitrarily high divergence probability at sufficiently large starts for each fixed supercritical parameter. Together with Proposition 3.9(b), this gives the two strict sides of the drift threshold. The behavior at $p=\log_3 2$ remains open in this analysis.

## ASSUMED-UNVERIFIED

The preregistration and source comparison identify the published question and its exact model. Exhaustive literature completeness remains unverified.
