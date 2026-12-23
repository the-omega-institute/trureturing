---
slug: agama-2020-complete-sets-conjecture-3-2-completion
bibkey: agama2020completesets
doi: 10.1007/s13226-020-0433-5
url: https://arxiv.org/abs/1802.05124v2
triage: theorem
motivation_gids:
  - D5/S3/Arith/Congruence/LaymanOddPowerFactorialResidue.factorial_dvd_triangular_of_not_odd_prime
---

# Complete extensions of finite integer sets in Agama’s Conjecture 3.2

## Problem

Agama’s Conjecture 3.2 in arXiv v1 says “Every finite set
$T\subset\mathbb Z$ can be completed in $\mathbb Z$.” Both v2 and the
journal print the same sentence with $\mathbb N$ in place of $\mathbb Z$.
Completion is read as containment in a finite complete superset. For
a finite set $A$, put $S(A)=\sum_{a\in A}a$ and $P(A)=\prod_{a\in A}a$.
Definitions 2.1 and 3.1 require $P(A)=bS(A)$ for a multiplier $b$ in the
ambient domain. We use empty sum $0$ and empty product $1$. The equation
applies at sum zero, and a set with product zero has multiplier $0$ in
any domain containing zero.
[arXiv v1, pp. 2, 5](https://arxiv.org/pdf/1802.05124v1#page=5) ·
[arXiv v2, pp. 2, 5](https://arxiv.org/pdf/1802.05124v2#page=5) ·
[Journal, pp. 818, 822](https://insa.nic.in/writereaddata/UpLoadedFiles/IJPAM/Vol51_2020_3_ART04.pdf#page=6)

## Motivation

For positive elements, a complete nonempty set has a positive
integer quotient. Agama’s preceding Corollary 1 already gives positive
completion via an odd initial interval. The event in #37666 asks for the
least number of new positive elements in a **strict** complete extension,
including when $T$ is empty or is already complete.
[Agama source note](https://github.com/the-omega-institute/trureturing/blob/6c6f4b9d5e9a8cc7c476c72bbcf5294dd0ee2b18/Library/Asymptotics/agama2020completesets.md) ·
[Registered event](https://github.com/the-omega-institute/trureturing/issues/37666#issuecomment-7314168374)

## Gap

Agama’s Theorem 3.4 uses zero to make a product vanish. His Corollary 1
gives completeness of every odd positive interval $[1,N]$ in all three
editions. Related factorial divisibility data predate the paper. OEIS
A069268, contributed by Reinhard Zumkeller in 2002, tabulates
$\gcd(N!,N(N+1)/2)$. Its current formula gives the full triangular number
at every odd $N$. OEIS A119690, contributed by Paolo P. Lava and Giorgio
Balzarotti in 2006, records the corresponding factorial remainders. John
W. Layman’s 2010 comment gives the conjectural odd-power residue pattern.
[Agama, Theorem 3.4](https://arxiv.org/pdf/1802.05124v1#page=4) ·
[Agama, Corollary 1](https://insa.nic.in/writereaddata/UpLoadedFiles/IJPAM/Vol51_2020_3_ART04.pdf#page=5) ·
[A069268](https://oeis.org/A069268) · [A119690](https://oeis.org/A119690)

Dave Benson gave the prescribed-multiplier formula
$x=mS/(P-m)$ for the added point in 2025. For a fixed set with
$P\ge3$, taking $m=P-1$ gives the positive integer construction below.
The answer provides that formula in a real-sequence problem. The
small-product analysis supplies the sharp classification for finite
positive integer sets. The MathDB entry lists positive completion as
open. The original corollary already implies it.
[Benson’s answer](https://mathoverflow.net/a/495578) ·
[MathDB 338449](https://mathdb.com/p/338449)

## Route

**The signed version.** If $0\notin T$, adjoin $0$. If $0\in T$,
adjoin any fresh integer. Either way the product is zero and one new
element suffices. The same proof works if $\mathbb N$ includes zero.

**Agama’s Corollary 1.** For odd $N>1$, the sum of $[1,N]$ is
$N(N+1)/2$. The two distinct integers $N$ and $(N+1)/2$ lie in the
interval. Their product is its sum and divides its product $N!$.
For $N=1$, both the sum and the product equal $1$. Every finite
positive $T$ lies strictly inside $[1,N]$ for some odd $N$ larger
than all its elements. This proves the original positive existence
claim using the earlier same-paper corollary.
[arXiv v1, p. 5](https://arxiv.org/pdf/1802.05124v1#page=5) ·
[arXiv v2, p. 5](https://arxiv.org/pdf/1802.05124v2#page=5) ·
[Journal, pp. 821–822](https://insa.nic.in/writereaddata/UpLoadedFiles/IJPAM/Vol51_2020_3_ART04.pdf#page=5)

**Optimal positive extension.** Let $S=S(T)$ and $P=P(T)$. If
$P\ge3$, then $T$ is nonempty and each of its elements is at most
$S$. Set $x=(P-1)S$. It satisfies $x>S$, so it is positive and fresh.
The new sum is $PS$ and the new product is $(P-1)PS$.

If $P<3$, each element is at most $2$. The empty set extends by one
point to $\{1\}$. The set $\{1,2\}$ extends by one point to
$\{1,2,3\}$, whose sum and product both equal $6$. That same triple
extends either singleton $\{1\}$ or $\{2\}$ by two points.

For $a\in\{1,2\}$, suppose adjoining a positive $x\ne a$ to
$\{a\}$ gives completeness. Then $a+x\mid ax$, and subtraction from
$a(a+x)$ gives $a+x\mid a^2$. For $a=1$, the divisor would exceed $1$.
For $a=2$, the only divisor of $4$ exceeding $2$ is $4$, forcing $x=2$.
This excludes a single fresh addition for both singletons. Strictness
requires at least one new point in every case.

## Falsifier

A complete two-element positive set containing $1$ or $2$ would
contradict the asserted singleton obstruction. An input outside those
two singletons with no positive one-point extension, or an odd $N$ for
which the interval product is indivisible by its sum, would contradict
the corresponding constructive proof.

## Evidence

The two-thread Lean 4.35 replay checks strict signed completion by one
integer, positive strict completion by at most two points, and the
one-point criterion as a cardinality statement on the actual set
difference. A separate two-thread check verifies Corollary 1 on the
finite interval `Finset.Icc 1 N`, including $N=1$. The natural
divisibility to integer divisibility bridge and positivity transport
the result to the paper’s definition. The checked results use only
`propext`, `Classical.choice` and `Quot.sound`.
[Public proof](https://github.com/the-omega-institute/trureturing/issues/37666#issuecomment-7315297072)

## Triage

**Proved** for the signed and positive completion readings. The
minimum for strict positive completion is **two** for $\{1\}$ and
$\{2\}$, and **one** for every other finite positive $T$. Credit
for the original positive existence argument belongs to Agama’s
Corollary 1. Benson’s formula supplies the positive one-point
construction for $P\ge3$. The coordinating Codex session proposed the
sharp classification for #37666 before the forecasts, and the proof
checks its exact scope.
[#37666](https://github.com/the-omega-institute/trureturing/issues/37666)

## ASSUMED-UNVERIFIED

Priority for the full sharp classification remains unverified. The
accessible records for Pelling’s 1999 Problem 10745 and the 2001
Pelling–Roush solution establish their bibliographic relationship to
sum-divides-product questions. Their mathematical text was unavailable
in the checked sources. No pertinent text by Rob Pratt was verified.
[Pelling](https://www.jstor.org/stable/2589479) ·
[Pelling–Roush](https://www.jstor.org/stable/2695283)
