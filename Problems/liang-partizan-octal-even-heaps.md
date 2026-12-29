---
slug: liang-partizan-octal-even-heaps
bibkey: liang2026partizanoctal
doi: 10.48550/arXiv.2612.33204
url: https://arxiv.org/html/2612.33204v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/PartizanGame/Octal072031.heap_even
---

# Even single heaps in Liang's 0.72:0.31

## Problem

In §6.3 of Kai Liang's *The Budgetary Hierarchy of Partizan Octal Games*,
arXiv:2612.33204v1, the $0.72:0.31$ example in Problem 8.7 asks for a
strict inductive proof of the observed even-heap values. Write $G(n)$ for
the normal-play short game of one heap of size $n$, $\ast=\{0\mid0\}$,
and $U=\{0\mid\ast\}$. The claim is

$$
G(2)=-U,\qquad G(4)=0,\qquad G(2m)=(2m-4)U\quad\text{for every integer }m\ge3.
$$

Left may remove one token and take the whole heap, leave one nonempty heap,
or split the remainder into two nonempty heaps. Left may also remove two
tokens and leave one nonempty heap. Right may remove one token and take the
whole heap or leave one nonempty heap, and may remove two tokens only by
taking the whole heap. A whole-heap move requires the removal count to
equal the heap size. Splits and multiples of $U$ use disjunctive sum, and
the displayed equalities are short-game equalities in Conway's order.
[Source passage](https://arxiv.org/html/2612.33204v1#S6.SS3)

## Motivation

`LiangOctal.heap_even` gives the two small even values and the uniform
formula for all even sizes from six onward.

## Gap

The source reports the formula from numerical evaluations and leaves its
inductive proof open. Issue #47965 records the exact three clauses for
the even-heap part of the example.
[Preregistration](https://github.com/the-omega-institute/trureturing/issues/47965)

## Route

1. Evaluate the heaps through size five directly. For $n\ge3$, the
   recurrence gives Right the sole option $G(n-1)$. Left has $G(n-1)$,
   $G(n-2)$, and all sums $G(i)+G(j)$ for positive $i,j$ with $i+j=n-1$.
2. Induct on size, keeping the odd values as well. For $n\ge4$ the
   induction formula is $(n-4)U+(n\bmod2)\ast$. Use cancellation of two
   stars and the small-heap comparisons to bound every split.
3. When $n$ is even and at least six, every split is at most
   $(n-6)U+\ast$, attained by splitting off a singleton. When $n$ is
   odd and at least seven, every split is at most $(n-4)U$. The two
   bounds and the neighboring heap values verify both Conway
   inequalities for the proposed value in the respective cases.

## Falsifier

A size in the displayed statement at which one Conway inequality fails
would disprove the formula. An equivalent witness is a sum context and
a choice of starting player in which the actual heap and the proposed
value give different winners.

## Evidence

The strong induction proves the formula at arbitrary even size. The
preregistration links an independent Lean replay of the argument.
[Replay record](https://github.com/the-omega-institute/trureturing/issues/47965#issuecomment-8176819938)

## Triage

`theorem`. The three even-heap clauses from §6.3 are the resolution target.

## ASSUMED-UNVERIFIED

The literature evidence is limited to the fixed edition and the screen
recorded in Issue #47965.
