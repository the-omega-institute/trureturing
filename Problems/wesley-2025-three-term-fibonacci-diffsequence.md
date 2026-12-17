---
slug: wesley-2025-three-term-fibonacci-diffsequence
bibkey: wesley2025improved
doi: 10.5281/zenodo.15091079
url: https://math.colgate.edu/~integers/z29/z29.pdf
triage: theorem
motivation_gids:
  - D5/S3/Arith/Additive/FibonacciSuperAccessibility.fibSet
  - D5/S3/Arith/Additive/FibonacciSuperAccessibility.HasDiffSeq
---

# Wesley's three-term Fibonacci diffsequence conjecture

## Problem

William J. Wesley, *Improved Ramsey-Type Theorems for Fibonacci Numbers and
Other Sequences*, arXiv:2211.05167v1, §4.3, Conjecture 11, p. 13, and INTEGERS **25**
(2025), A29, §4.3, Conjecture 1, printed p. 16, states:

> $\Delta(F,3;4) = n(AP_F,4;2) = \infty$.

The first clause, $\Delta(F,3;4)=\infty$, is the problem in this dossier. Here
$F=\{1,2,3,5,8,\ldots\}$ and $\Delta(D,k;r)$ is the least $N$ for which every
$r$-coloring of $[N]=\{1,\ldots,N\}$ contains a monochromatic $k$-term
$D$-diffsequence. The value is $\infty$ when no such $N$ exists. Literally, for
every positive $N$ there is a coloring of $[N]$ with palette $\{1,2,3,4\}$ such
that no $x_0<x_1<x_2$ in one color has both $x_1-x_0$ and $x_2-x_1$ in $F$.
[arXiv v1](https://arxiv.org/abs/2211.05167v1) · [Journal PDF](https://math.colgate.edu/~integers/z29/z29.pdf#page=16) · [Preregistration](https://github.com/the-omega-institute/trureturing/issues/23410)

## Motivation

Wesley's parity lift sends a two-coloring for half the even Fibonacci gaps to
a four-coloring for Fibonacci gaps. The source proves avoidance for four-term
diffsequences in four colors. The conjecture asks for avoidance with one fewer
term at the same palette size.

## Gap

A four-term obstruction permits monochromatic triples. Since the two gaps of a
triple can differ, a proof must handle every ordered pair of allowed gaps.

## Route

Write $u_0=0$, $u_1=1$, and $u_{m+2}=4u_{m+1}+u_m$. The even positive
Fibonacci values are $F_{3m}=2u_m$ for $m\ge1$. Set $\lambda=2-\sqrt5$ and
$\alpha=1/4-\lambda/2$. The recurrence with the same coefficients and
initial values $h_0=2$, $h_1=1$ gives $4\alpha u_m+2\lambda^m=h_m$.
Modulo $4$, $h_m$ equals $1$ for odd $m$ and $2$ for even $m$. Since
$-1/4<\lambda<0$, the fractional displacement $\{\alpha u_m\}$ lies
strictly between $1/4$ and $1/2$ at every positive index.

Color $y$ by the half of the unit circle containing $\{\alpha y\}$, using
$[0,1/2)$ and $[1/2,1)$. A step of the displayed size that stays in the same
half cannot wrap. Two such steps move by more than $1/2$, so three terms
cannot share that color. Color $n$ by its parity and the half-circle color
of $\lfloor n/2\rfloor+1$. A monochromatic triple has even gaps, which
halve to two $u_m$ values and contradict the half-circle bound.

## Falsifier

A positive $N$ for which every four-coloring of $[N]$ has a monochromatic
three-term $F$-diffsequence would refute the first clause. A monochromatic
triple for the displayed coloring would refute the construction.

## Evidence

`D5.S3.Arith.Additive.WesleyFibonacciFourColoring.result` gives one
`c : ℕ → ℕ` with $1\le c(n)\le4$ on all naturals. For each natural color
$j$ in that range, `HasDiffSeq fibSet {n | c n = j} 3` is false.
`HasDiffSeq` starts at a positive natural and requires the later terms to be
strictly increasing. Consequently the color class restricted by $n\le N$
represents exactly the positive interval for this predicate. The same
witness gives the literal finite claim from the preregistration.

```lean
∀ N : ℕ, 1 ≤ N →
  ∃ c : ℕ → ℕ,
    (∀ n : ℕ, 1 ≤ n → n ≤ N → 1 ≤ c n ∧ c n ≤ 4) ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
      ¬ HasDiffSeq fibSet {n : ℕ | n ≤ N ∧ c n = j} 3
```

[Lean source](../D5/S3/Arith/Additive/WesleyFibonacciFourColoring.lean) · [Source note](../Library/RecurrenceAlgebraic/wesley2025improved.md)

## Triage

`theorem` for $\Delta(F,3;4)=\infty$.

## ASSUMED-UNVERIFIED

Publication priority beyond the two cited primary versions remains unverified.
