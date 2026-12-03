---
slug: lachmann-wiart-2021-ordered-continued-fraction-coefficients
bibkey: lachmann2021area
doi: null
url: https://arxiv.org/abs/2109.11222v1
triage: theorem
motivation_gids:
  - D5/S1/Depth/ContinuedFractions/CompleteQuotientRecursion
---

# Lachmann–Wiart Conjecture A.5 on ordered continued-fraction coefficients

## Problem

Let $\Delta=[\overline{a_0,\ldots,a_{\ell-1}}]$ be a purely periodic
quadratic integer in the regular continued fraction convention. If
$w_1>\cdots>w_m$ lists the set $\{a_0,\ldots,a_{\ell-1}\}$ in decreasing
order, Conjecture A.5 asks whether $nw_n\le a_0$ for all $1\le n\le m$.
[arXiv:2109.11222v1, Appendix A, p. 28](https://arxiv.org/pdf/2109.11222v1#page=28) ·
[Bibliographic note](../Library/Tower/lachmann2021area.md)

## Motivation

The conjecture bounds the large digits simultaneously by rank within a
single period. The frozen `CompleteQuotientRecursion` module gives
background on inverse steps and the constant discriminant in a chain of
quadratic complete quotients.

## Gap

The discriminant and monic polynomial constrain the digits of a
quadratic integer, yet the rank bound fails for
$\Delta=(75+\sqrt{5641})/2$. Here $a_0=75$ and $w_7=11$.

## Route

Put $s=\sqrt{5641}$ and $X=(75+s)/2$. The inequalities
$75^2<5641<76^2$ give $75<s<76$. A rational square root of an integer
is an integer, since a prime dividing the denominator in lowest terms
would also divide the numerator. Thus $s$ and $X$ are irrational.
Substitution gives $X^2-75X-4=0$, so $X$ is a quadratic integer.

Write the current complete quotient as $(p+s)/q$ with $q>0$, initially
$(p,q)=(75,2)$. Compute $p+75=aq+r$ by Euclidean division, with
$0\le r<q$. The fractional part is $(r+s-75)/q$, strictly between $0$
and $1$, so $a$ is the actual floor. With $b=aq-p$, taking the reciprocal
replaces $(p,q)$ by $(b,(5641-b^2)/q)$. This follows from
$q/(s-b)=(s+b)/((5641-b^2)/q)$. Each quotient in the integer
recurrence is exact. Initially $q\mid5641-p^2$, and
$b\equiv-p\pmod q$ gives $q\mid5641-b^2$. The product
$q q'=5641-b^2$ supplies the invariant at the next state. In the orbit
below the new denominator $q'$ is always positive.

Starting at $(75,2)$, iterate this update for $115$ steps. The complete
digit block is shown in order, with line breaks every ten digits.

```text
75 18  1  3  4  2  3  1  2  1
 1  1  3  3  7  4  1  6  1  2
 2  1  1  5  1  2 24  1  2  5
 1 11  1  2 12  5  1  2  3  2
 2 14  1  1  1  1  3  6  1  1
 4  2  7  1  8  1  1 37 37  1
 1  8  1  7  2  4  1  1  6  3
 1  1  1  1 14  2  2  3  2  1
 5 12  2  1 11  1  5  2  1 24
 2  1  5  1  1  2  2  1  6  1
 4  7  3  3  1  1  1  2  1  3
 2  4  3  1 18
```

The state at index $114$ is $(69,8)$ with digit $18$, and its
successor is the initial state $(75,2)$. The real algorithm therefore
repeats from digit zero. The digit $75$ occurs only at index zero
in the block, so any smaller positive period is impossible. The
descending distinct values are $75,37,24,18,14,12,11,8,7,6,5,4,3,2,1$.

## Falsifier

The witness lies in the stated domain and attains $11$ at zero-based
indices $31$ and $84$. Exactly six distinct period digits exceed $11$,
so the inequality at rank seven reads $77\le75$.

## Evidence

As an independent calculation, take $N=10^{130}$ and
$R=\lfloor\sqrt{5641N^2}\rfloor$ by integer square root. The ordinary
Euclidean algorithm on the rational endpoints
$(75N+R)/(2N)$ and $(75N+R+1)/(2N)$ gives the same first $115$ digits
with nonzero remainders. At each common digit, both endpoints and the
intervening complete quotients lie in the same open unit interval.
The map $x\mapsto 1/(x-a)$ is continuous and decreasing there.
Iterating this argument certifies the prefix for $X$.

For the product of matrices
$\begin{pmatrix}a_i&1\\1&0\end{pmatrix}$ in increasing index order,
write the entries as $A,B,C,E$ in row order. Their values are

| Entry | Value |
| --- | ---: |
| $A$ | `22614497413657528731329904741536033710343595584550014343` |
| $B$ | `1205250070615921054752032554737337354349270614717891240` |
| $C$ | `301312517653980263688008138684334338587317653679472810` |
| $E$ | `16058589609008954729294340210958316294771558589553593` |

The determinant is $-1$, $A-E=75C$, and $B=4C$. The associated
fractional linear map fixes $X$ because its fixed-point polynomial
is $C(X^2-75X-4)$. The map is injective on positive inputs and sends
the complete quotient at index $115$ to $X$. This gives an independent
return to the starting value.

GPT Pro supplied the candidate before the posted forecasts. The
registered verification event is satisfied by the monic polynomial,
irrationality, the closed real orbit and the seven distinct values at
least $11$. The issue also contains an earlier public proof of the
same counterexample.
[Issue](https://github.com/the-omega-institute/trureturing/issues/37494) ·
[Verification registration](https://github.com/the-omega-institute/trureturing/issues/37494#issuecomment-7309173291) ·
[Posted proof](https://github.com/the-omega-institute/trureturing/issues/37494#issuecomment-7309219440)

## Triage

The integer calculation refutes Conjecture A.5 as stated in the
preprint. A standalone Lean check against pinned Mathlib covers the
original regular continued-fraction witness and the negation of the
rank inequality. The repository's formal admission and freeze for this
counterexample are pending.

## ASSUMED-UNVERIFIED

The wording, numbering and disposition of the conjecture in the
journal appendix remain unverified. Priority is open after a bounded
literature search. [Journal DOI](https://doi.org/10.1016/j.jco.2022.101724)
