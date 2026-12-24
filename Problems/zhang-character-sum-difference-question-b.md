---
slug: zhang-character-sum-difference-question-b
bibkey: zhang2025problems
doi: 10.48550/arXiv.2506.17235
url: https://arxiv.org/abs/2506.17235v1
triage: theorem
motivation_gids:
  - D5/S3/ArithSums/ZhangCharacterSumDifferenceInfinitude.result
---

# Zhang's Question (B) on polynomial character sums

## Problem

Wenpeng Zhang asks in *Some interesting number theory problems*, arXiv:2506.17235v1, printed page 3, equation (2)

> (B). Whether there are infinitely many pairs of fundamentally different
> integer coefficients polynomials f(x) and g(x) (That is, (f(x)/p) ≠ (g(x)/p)) such
> that Σ_{x=1}^{p−1} (f(x)/p) − Σ_{x=1}^{p−1} (g(x)/p) = c,
> where c is a fixed constant.

The preceding corollary quantifies over every odd prime. On that reading, `result` gives one integer `c = 1` and an infinite set of ordered pairs in `Polynomial ℤ × Polynomial ℤ`. At every prime `p ≠ 2`, each pair satisfies `FundamentallyDifferent` and has `characterSum p f - characterSum p g = c`. The two symbols must disagree at some input in `1 ≤ x < p`, the same interval used for the sums. [Zhang, p. 3](https://arxiv.org/pdf/2506.17235v1#page=3)

## Motivation

The question asks for infinitely many polynomial pairs sharing one constant over all odd primes. The fixed nonzero summation domain allows a shift to change just one term.

## Gap

The frozen Question (D) refutation gives a single pair \((X^2,(X+1)^2)\). Question (B) requires infinitely many ordered pairs. Nica's Example 5.3 gives a direct proof of identity (1), answering Question (A). [Question (D) dossier](https://github.com/the-omega-institute/trureturing/blob/dev/Problems/zhang-character-sum-difference-question-d-refutation.md) · [Bibliography note](https://github.com/the-omega-institute/trureturing/blob/dev/Library/ArithSums/zhang2025problems.md) · [Nica, Example 5.3](https://arxiv.org/html/2507.09991v1#S5.Thmex3)

## Route

For each \(r\in\mathbb N\) choose \((X^2,(X-2^r)^2)\). At any odd prime \(p\), the shift \(2^r\) has a unique representative \(a\) in \(1,\ldots,p-1\). The first symbol is one throughout the interval. The second is zero at \(a\) and one elsewhere. Thus \(a\) witnesses fundamental difference and the difference of sums is one. Equality of two pairs forces \((2^r-2^s)^2=0\) by evaluating their second polynomials at \(2^r\). Strict increase of powers of two then gives \(r=s\).

## Falsifier

A prime and shift at which the summand difference fails, or distinct exponents giving identical polynomial pairs, would invalidate the construction.

## Evidence

The Lean declaration `result` uses the per-prime identity and disagreement witness in `shift_pair`. [Lean source](../D5/S3/ArithSums/ZhangCharacterSumDifferenceInfinitude.lean)

## Triage

The argument isolates the effect of omitting the zero input. On the full field, each square of a linear polynomial has exactly one zero and both sums are \(p-1\). On \(1,\ldots,p-1\), only the shifted square retains its root when the shift is nonzero modulo \(p\). Any such shift has difference one by `D5/S3/ArithSums/ZhangCharacterSumDifferenceInfinitude.shift_pair`; a shift divisible by \(p\) gives identical symbols by reduction modulo \(p\). The family witnesses infinitely many distinct ordered pairs over \(\mathbb Z[X]\). Question (C)'s classification remains open here. The frozen answer to Question (D) already follows from a single pair with difference one.

## ASSUMED-UNVERIFIED

The result applies to arXiv:2506.17235v1. The literature assessment identified no earlier answer to Question (B) within its search scope. Publication priority and the journal counterpart are outside the scope of this result. [Literature assessment](https://github.com/the-omega-institute/trureturing/issues/13770) · [Bibliography note](../Library/ArithSums/zhang2025problems.md)
