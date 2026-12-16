---
slug: he-post-2025-greedy-queue-two-run-limit
bibkey: hepost2025shufflesquares
doi: 10.48550/arXiv.2512.12077
url: https://arxiv.org/abs/2512.12077v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Probability/HePostExcursionStages.tendsto_twoRuns
---

# The He–Post greedy queue limit for every two-run word

## Problem

Xiaoyu He and Logan Post define $c(w)=\lim_{t\to\infty}q_{2t+|w|}(w)/q_{2t}(\epsilon)$ for words with at most two runs. They ask, “It would be interesting to describe $c(w)$ more generally.” [Source, §5, p. 21](https://arxiv.org/pdf/2512.12077v1#page=21)

For either bit $i$, write the nonempty target as $w=i^a(1-i)^b$ with $a\ge1$ and $b\ge0$. Then the ratio converges to

$$
c(w)=\sum_{h=0}^{\infty}
\frac{h^{a-1}(h+1)^b}{(h+1)^a(h+2)^{b+1}}.
$$

The exponents are natural, with $0^0=1$ at $h=0$ when $a=1$. The case $b=0$ includes every monochromatic word. At the empty word, $q_{2t}(\epsilon)=2^{-2t}\binom{2t}{t}>0$, so its normalized probability is identically one and $c(\epsilon)=1$.

| Source clause | Lean counterpart |
| --- | --- |
| Greedy update, initially empty | Equation (2.1) in the source and `run [] input` using `step`. |
| Fixed nonempty word with at most two runs | `twoRuns bit a b` in `tendsto_twoRuns`, for every `bit : Bool` and `a b : ℕ` with `0 < a`. |
| Uniform finite prefixes of the fair stream | `q n w` counts length-`n` inputs ending at `w` and weights each by $2^{-n}$. |
| Limit with parity shift $2t+|w|$ | `tendsto_twoRuns` uses `2 * t + a + b` and denominator `q (2 * t) []`. |
| Empty word | `card_ending_empty` gives the count used in the positivity argument above. |

## Motivation

The source asks for the normalized probabilities of individual words, which can differ even among words of the same length. The exact series gives one formula for every pair of run lengths. This tier-one general question is preregistered at [#44915](https://github.com/the-omega-institute/trureturing/issues/44915).

## Gap

The source gives the empty-return count and describes the fixed-word normalization. The general series supplies the values requested in Section 5. The bounded literature screen in #44915 records the checked arXiv version and related-work searches. Wider literature coverage and publication priority remain unverified. [Canonical source note](../Library/Combinatorics/hepost2025shufflesquares.md)

## Route

Split each input at its last visit to empty. For a nonempty endpoint $w$, let $r_j(w)$ be the probability of ending there at time $2j+|w|$ during the first excursion. The last-empty split gives the exact renewal convolution. The ballot bound gives $r_j(w)\le C_w(j+1)^{-3/2}$. For fixed $j$, $q_{2(t-j)}(\epsilon)/q_{2t}(\epsilon)$ tends to one. Summable domination for $j\le t/2$ and a vanishing bound on the remaining normalized tail yield $c(w)=\sum_j r_j(w)$.

After the first bit, a stage begins with a monochromatic queue and ends on deletion of its last head bit. Stages include their entry and exclude their exit. Conditional on the initial color, stage $h$ reaches positive length $l+1$ with mass $h^l/(h+1)^{l+2}$. Summing over $l\ge0$ gives survival mass $1/(h+1)$. For the required head bit, a stage starting with $a+d$ symbols contributes the visit weight $2^{-(d+b)}\binom{d+b}{b}$. The first color is fair and the colors alternate, giving a factor of one half. The binomial series sums these weights to the term displayed above. The finite excursion decomposition identifies the resulting series with the renewal limit.

## Falsifier

A fixed run pair and head bit for which the exact normalized probabilities converge to a different value, or fail to converge, would falsify the claim. A finite-time mismatch with the limit alone gives no such counterexample. A mismatch in either exact finite stage count or in the last-empty convolution would falsify the corresponding proof step.

## Evidence

The settling declaration is `D5.S3.Combinatorics.Probability.HePostGreedyQueue.tendsto_twoRuns` in `D5/S3/Combinatorics/Probability/HePostExcursionStages.lean`. Its Scribe attaches one `OpenProblemResolutionClaim` of kind `Proved`. The direct proof combines `tendsto_normalized_queue` with `tsum_excursion_twoRuns`.

## Triage

| Item | State and scope |
| --- | --- |
| All nonempty two-run endpoints | Proved in Lean, including both initial head choices and $b=0$. |
| Empty endpoint | Follows in prose by positivity of the published empty-return count. |
| Source example $01$ | The series specializes in prose to $\sum_{h\ge0}(h+2)^{-2}$. Conjecture 5.5's evaluation as $\pi^2/6-1$ is tracked separately. [#44912](https://github.com/the-omega-institute/trureturing/issues/44912) |

## ASSUMED-UNVERIFIED

The literature screen is limited to the sources and searches recorded in #44915. Publication priority beyond that screen remains unverified.
