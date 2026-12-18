---
slug: laschos-2026-litts-lead-reversals
bibkey: laschos2026litts
doi: null
url: https://arxiv.org/html/2612.29309v1#S12.I1.i2
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Probability/LittsGame/LeadReversals.result
---

# Two lead reversals in Litt’s game

## Problem

For distinct words of equal length and equal probability with unequal weighted
proper self-overlap polynomials, Vaios Laschos asks, “Can the lead change its sign
more than once?” [Section 12(2), first sentence](https://arxiv.org/html/2612.29309v1#S12.I1.i2)

## Motivation

The players count overlapping occurrences in the same iid string. The lead is
Bob’s strict-win probability minus Alice’s. Section 10 gives a single reversal,
and the question asks whether multiple reversals can occur. [Source paper](https://arxiv.org/html/2612.29309v1)

## Gap

Equal word probabilities force equal expected counts at each horizon. To answer
the question one must establish three alternating signs for the strict-win
probability difference while preserving the word and overlap hypotheses.

## Route

Use the letter probabilities $(p,r,s)=(16,4,1)/21$ and words
$A=0^8 2 0^8$ and $B=1 0^9 1 0^6$. The word probabilities agree since $r^2=ps$.
At shift nine, $A$ agrees with itself and $B$ does not. Distinct starts of
occurrences of either word are at least nine positions apart and the two words
cannot match at the same start. Through length 33 this permits at most two
occurrences in total. Every event with two occurrences of the same word has
a unique increasing pair of starts. Its pair cylinder mass is computed by
multiplying the probabilities at jointly prescribed positions, with mass zero
for conflicting prescriptions. Since the mean score is zero, the lead is
Alice’s pair mass sum minus Bob’s.

## Falsifier

An overlap at a positive shift below nine, an incorrect strict-win convention
or a failure of any of the three alternating sign inequalities would defeat
the argument.

## Evidence

Let $C$ be the common word probability times $p^8s$. The pair sums give the
lead divided by $C$ as $1$, $-2/7$ and $635501848/1801088541$ at horizons
26, 27 and 33. Each probability is computed over increasing pairs of start
positions and prescribed letter coordinates. [Lean source](../D5/S3/Combinatorics/Probability/LittsGame/LeadReversals.lean) ·
[Preregistration](https://github.com/the-omega-institute/trureturing/issues/45379)

## Triage

### What the settlement shows

Proved by `LeadReversals.result`. Equal expected scores can coexist with
multiple reversals because the two players' double-hit probabilities can
alternate in which is larger. The correction using pairs of starts applies
through the horizons where at most two hits can occur in total. The separate
question about a bound in terms of word length remains open in this treatment.
[Source question](https://arxiv.org/html/2612.29309v1#S12.I1.i2)

## ASSUMED-UNVERIFIED

Publication priority is unverified. The bounded literature search and the
coverage gaps are recorded in the issue. [Preregistration](https://github.com/the-omega-institute/trureturing/issues/45379)
