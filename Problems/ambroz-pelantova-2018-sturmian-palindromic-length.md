---
slug: ambroz-pelantova-2018-sturmian-palindromic-length
bibkey: ambrozpelantova2018palindromiclength
doi: null
url: https://arxiv.org/abs/1808.08879v1
triage: theorem
motivation_gids:
  - D5/S1/Words/Palindromes/FridPrefix/PalindromicLength
---

# Ambrož–Pelantová Conjecture 6 on Sturmian palindromic length

## Problem

Conjecture 6 on printed page 2 of [arXiv:1808.08879v1](https://arxiv.org/abs/1808.08879v1) states:

> Let u be a Sturmian word whose slope has bounded coefficients in its continued fraction. Then
>
> $$\limsup_{n\to\infty}\frac{PL_u(n)}{\ln n}>0.$$

The word is a one-sided infinite sequence over the binary alphabet. It has exactly $n+1$ distinct contiguous factors of length $n$ at every $n\ge 0$. Its slope is the limit of the proportion of 1s in prefixes, as defined in Section 2, equation (1). For each $n$, $PL_u(n)$ is the maximum over those factors of their minimum palindrome factorization cost.

## Motivation

The frozen palindromic-length definition supplies the cost of a finite word. The conjecture asks whether that cost, maximized at each length in a fixed Sturmian language of bounded type, grows at least logarithmically along an unbounded sequence of lengths.

## Gap

Unbounded palindromic length alone allows arbitrarily slow divergence. A logarithmic lower bound requires witnesses with growing cost and a matching upper bound on the growth of their lengths. The bounded literature scope for the exact source statement is documented in [#35323](https://github.com/the-omega-institute/trureturing/issues/35323).

## Route

The number of distinct factors gives balance, and balance together with the slope limit identifies the factor language with the characteristic lower mechanical word. A palindrome and the reflected terminal phase give the same finite floor profile, so the initial and reflected terminal phases lie in one open rotation cell. At the convergent cutoff the width is at most $3/q_r$. A split cosine sum bounds the change of score per palindrome by $32\pi$. Averaging over $4q_{m+1}$ endpoints gives some prefix with score at least $(m-4)/2$. Telescoping over a minimal palindrome factorization bounds its cost below by $\lceil(m-4)/(64\pi)\rceil$. Single-letter pieces show that these lengths grow beyond every threshold. Since $q_k\le(B+1)^k$, comparison with the logarithm of the witness lengths gives the limsup bound.

## Falsifier

A one-sided binary word with the stated factor complexity and slope frequency, whose positive-index partial quotients are bounded by $B$ and whose ratio has limsup zero, would refute Conjecture 6. A limsup below $1/(64\pi\ln(B+1))$ would refute the stronger bound in the settling theorem.

## Evidence

The settling declaration is `D5.S1.Phase.SturmianPalindromicLength.sturmian_complexity_log_limsup_lower_bound` in `D5/S1/Phase/SturmianComplexityPalindromicLength.lean`. It proves the positive explicit bound in the extended reals. The exact declaration uses `Classical.choice`, `Quot.sound` and `propext` on the official Mathlib backend. The formal instance reads `true` as 1 and requires the prefix-frequency limit from the source definition of slope. The argument derives irrationality and the strict unit interval from the stated hypotheses.

## Triage

`theorem`. The single anchored proposition is Conjecture 6. The result also gives a lower bound depending only on the bound $B$ on the positive-index partial quotients. The separate Fibonacci constant and the converse at a fixed slope are beyond the result's scope.

## ASSUMED-UNVERIFIED

Literature completeness outside the bounded screen in [#35323](https://github.com/the-omega-institute/trureturing/issues/35323) is unverified. The source-owned four-slot registrations remain pending. The [§3.9 registration disclosure](https://github.com/the-omega-institute/trureturing/issues/35323#39-four-slot-registration-handoff-for-conjecture-6) lists the 23 declaration names and the missing evidence.
