---
bibkey: gravgaardlee2026decomposition
authors: Maiken Gravgaard and Ying Wai Lee
year: 2026
title: Decomposition of real numbers into sums of Lüroth sets
doi: null
url: https://arxiv.org/html/2506.12513v2#S2.Thmtheorem8
claim: Conjecture 2.8 asserts that the union of bounded-digit regular continued-fraction classes plus its complement in the closed unit interval covers every residue modulo one.
strata_touched:
  - D5/S1/Depth/ContinuedFractions/GravgaardLeeZeroResidue
license: citation-only
triage: anchor
---

## Verified locator

- Conjecture 2.8 in §2.1 of arXiv:2506.12513v2, dated 17 February 2026. [Source](https://arxiv.org/html/2506.12513v2#S2.Thmtheorem8)

## Source statements

Section 1 defines $A+B$ as the Minkowski sum. It defines congruence
$A\equiv C\pmod 1$ by $A+\mathbb Z=C+\mathbb Z$.

Section 1.1 defines

$$
F_{\le k}=\{[a_1,a_2,a_3,\ldots] : 1\le a_n\le k\text{ for every }n\},
\qquad
[a_1,a_2,a_3,\ldots]=\frac{1}{a_1+\frac{1}{a_2+\frac{1}{a_3+\cdots}}}.
$$

Writing $B=\bigcup_k F_{\le k}$, Conjecture 2.8 asserts

$$
B+\bigl([0,1]\setminus B\bigr)\equiv\mathbb R\pmod 1.
$$

## Scope

The displayed conjecture uses the full complement in $[0,1]$. That
complement includes the endpoints and all rationals in the interval,
alongside irrationals with unbounded digits. The surrounding prose
motivates the conjecture through Diophantine approximation. The formal
target is the displayed regular continued-fraction claim, with congruence
represented by equality of fractional parts.

The source check is bounded to arXiv v2. Publication priority, later
settlements, and agreement with a journal version are ASSUMED-UNVERIFIED.
[Problem dossier](../../Problems/gravgaard-lee-2026-conjecture-2-8.md)
