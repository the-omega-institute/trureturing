---
bibkey: ambrozpelantova2018palindromiclength
authors: Petr Ambrož and Edita Pelantová
year: 2018
title: A note on palindromic length of Sturmian sequences
doi: null
url: https://arxiv.org/abs/1808.08879v1
claim: Conjecture 6 asks for a positive logarithmic limsup of the maximum factor palindromic length for each Sturmian word of bounded type.
strata_touched:
  - D5/S1/Phase/SturmianComplexityPalindromicLength.sturmian_complexity_log_limsup_lower_bound
license: citation-only
triage: anchor
---

# A note on palindromic length of Sturmian sequences

## Verified locator

Version 1, https://arxiv.org/abs/1808.08879v1. Printed page 2 defines
$PL_u(n)$ and states Conjecture 6. Printed page 3, Section 2, equation (1),
defines the slope by the limiting frequency of the letter 1 and specifies
Sturmian complexity as exactly $n+1$ distinct length-$n$ factors for every
$n\ge 0$.

## Cited scope

Conjecture 6 states:

> Let u be a Sturmian word whose slope has bounded coefficients in its continued fraction. Then
>
> $$\limsup_{n\to\infty}\frac{PL_u(n)}{\ln n}>0.$$

Here $PL_u(n)$ is the maximum, over the length-$n$ factors of the same
one-sided word $u$, of the minimum number of palindromes that concatenate
to the factor. Empty pieces can be discarded from any factorization.

The repository reads `true` as the letter 1. The stream position `k` in
`GenContFract.of α` supplies coefficient $a_{k+1}$, so a single natural
bound $B$ applies to every positive-index partial quotient. The proved
bound is $1/(64\pi\ln(B+1))$. The limiting ratio can be taken over
$n\ge 2$ since changing finitely many initial values leaves the limsup
unchanged.

The bounded literature screen and the proposed proof mechanism are recorded
in the preregistration. Conjecture 5 states a separate Fibonacci constant.
[Preregistration #35323](https://github.com/the-omega-institute/trureturing/issues/35323)
