---
slug: wesley-2025-four-term-fibonacci-gap
bibkey: wesley2025improved
doi: 10.5281/zenodo.15091079
url: https://math.colgate.edu/~integers/z29/z29.pdf
triage: theorem
motivation_gids:
  - D5/S3/Arith/Additive/FibonacciSuperAccessibility.fibSet
  - D5/S3/Arith/Additive/FibonacciSuperAccessibility.HasAP
---

# Wesley's four-term Fibonacci-gap conjecture

## Problem

The second conjunct of William J. Wesley's Conjecture 1 in §4.3, p. 16, is $n(AP_F,4;2)=\infty$. For every positive integer $N$, there is a two-coloring of $\{1,\ldots,N\}$ in which no progression $x,x+d,x+2d,x+3d$ with $d$ a positive Fibonacci number is monochromatic. [Journal article](https://math.colgate.edu/~integers/z29/z29.pdf)

The strengthened statement uses a single coloring of the naturals that avoids all such monochromatic progressions with a positive start. Its restrictions give the required colorings for every $N$, including the empty initial interval at $N=0$.

## Motivation

Wesley's Theorem 2 gives the two-color avoidance result for five terms. The four-term problem asks for a coloring that separates at least two of the first four terms for every positive Fibonacci common difference.

## Gap

A coloring that avoids five terms can still contain four terms of one color. The rotation construction needs a uniform four-term exclusion across positive starting points and positive Fibonacci gaps for one coloring to work on every initial interval.

## Route

Let $\varphi=(1+\sqrt{5})/2$, $\psi=(1-\sqrt{5})/2$, and $\alpha=(2+\varphi)/5$. Color $n$ by the half-open interval $[0,1/2)$ or $[1/2,1)$ containing $\{\alpha n\}$. The Fibonacci identity $5\alpha F_m=2F_m+F_{m+1}-\psi^m$ and the mod-$5$ residue cycle $(1,3,4,2)$ give $1/6<\{\alpha F_m\}<5/6$ for $m\ge4$ using $|\psi^m|\le(5/8)^4<1/6$. The indices $1,2,3$ give the gaps $1,1,2$ and satisfy the same strict bounds.

Write $\delta=\{\alpha d\}$. Each step within a single color half has displacement $\delta$ or $\delta-1$. The first possibility forces $\delta<1/2$ and the second forces $\delta>1/2$, so three such steps must all have the same displacement. Its absolute value is greater than $1/6$, and the first-to-fourth displacement would exceed $1/2$. Any monochromatic progression in a restriction to $[1,N]$ would lie in the same global color class.

## Falsifier

A positive $N$ for which every two-coloring of $[1,N]$ contains a monochromatic four-term progression with positive Fibonacci gap would contradict the conjectured equality. A four-term monochromatic progression for the specified rotation coloring would contradict the construction.

## Evidence

The Lean statement `D5/S3/Arith/Additive/WesleyFibonacciFourTermAvoidance.two_coloring` quantifies once over a coloring `c : ℕ → Fin 2`. For each color `j`, the global class consists of naturals `n` with `c n = j`. For each `N : ℕ`, the restricted class also requires a witness of `n ∈ Set.Icc 1 N`, so it uses the same `c n` and is empty when `N = 0`. Both clauses use `HasAP fibSet` at length `4`. Here `fibSet` consists of values `Nat.fib m` with `1 ≤ m`, and `HasAP` requires `1 ≤ x` and all four indexed terms `x + i * d` to belong to the color class. [Lean source](../D5/S3/Arith/Additive/WesleyFibonacciFourTermAvoidance.lean) · [Source note](../Library/RecurrenceAlgebraic/wesley2025improved.md)

## Triage

`theorem` for the second conjunct of Conjecture 1. The common difference is fixed across the four terms.

## ASSUMED-UNVERIFIED

Literature coverage here is confined to the cited journal article. Publication priority and avoidance statements beyond the displayed scope remain unverified.
