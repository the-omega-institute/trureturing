---
slug: ding-2026-dual-indicator-kernel-rank
bibkey: ding2026metaautomatic
doi: null
url: https://arxiv.org/abs/2612.17056v1
triage: theorem
motivation_gids:
  - D5/S1/Recurrence/DingDualIndicator/KernelRank.ding_q4_arxiv
---

# Ding’s quadratic rank law for the dual indicator sequence

## Problem

Yubo Ding’s arXiv v1 preprint, *Structure, Complexity, and Sharp Boundaries
of Meta-Automatic and Meta-Regular Sequences*, asks in Section 13,
Question 4, whether $\operatorname{rank}_2(b_{2^r})=r^2+3r+3$ for every
$r\ge1$. Definition 1 gives the rational-span meaning of the rank.
[Question 4](https://arxiv.org/html/2612.17056v1#S13.I1.i4.p1.1) · [#43837](https://github.com/the-omega-institute/trureturing/issues/43837)

### Statement echo

| Source clause | Lean counterpart |
| --- | --- |
| Every $r\ge1$, with modulus $2^r$ | A natural $r$ and $1\le r$. |
| $b(0)=0$ and $b(1)=1$ | The initial conditions of the integer recurrence. |
| $b(2n)=b(n)$ and $b(2n+1)=b(n)+b(n+\mathbf1_{2^r\mid b(n)})$ | Both rules at every natural $n$, with integer divisibility and a natural indicator shift. |
| Every $n\mapsto b(2^e n+j)$ for $e\ge0$ and $0\le j<2^e$ | The full generator range, indexed by $\Sigma e:\mathbb N,\operatorname{Fin}(2^e)$, with $n$ ranging over $\mathbb N$. |
| Dimension of the rational span | Termwise rational cast, $\mathbb Q$-linear span, finite dimensionality, and exact dimension $r^2+3r+3$. |

The natural-valued construction provides an integer solution at every
exponent. Strong induction shows that every integer solution is this one.

## Motivation

The conjectured rank counts the independent observations of the recurrence
available through arbitrary binary suffixes. The paper gives the first
three ranks, and Question 4 asks for a uniform dimension formula.

## Gap

The settlement is a proof of the full equality for the power-of-two
moduli in Question 4. Its scope is the rational rank of the full 2-kernel.
The minimal-equation clause for $b_2$ in Question 5 has its own dossier.
[Question 5 dossier](ding-2026-dual-indicator-mahler-order-modulus-two.md)

The scoped preregistration screen recorded
no later proof in its arXiv and Crossref results and zero indexed citing
works on OpenAlex. Literature completeness is `ASSUMED-UNVERIFIED`.

## Route

Lift each pair $(b(n),b(n+1))$ into its residue block. The $A$ and $C$
blocks span rational planes, and the $B$ blocks span the line $y=2x$.
Actual lifted pairs span their direct sum, of dimension $r^2+4r+2$.

Evaluation on actual states injects the span of the suffix-output
functionals into the space of rational sequences, with image the full
2-kernel span. Applying $L^2-L$ isolates the $C$ first coordinates
through triangular first returns. Then the $A$-block arrival times
recover the remaining pair coordinates after removing the paired
$B$ contributions. The common kernel consists exactly of sums of
$c_i\bigl(B_i(1,2)-C_{i+1}(0,2)\bigr)$ with $\sum_i c_i=0$.
Its dimension is $r-1$, so rank-nullity gives $r^2+3r+3$.

## Falsifier

A positive exponent for which the full rational-span dimension differs
from the polynomial would refute the proposed law. Source fidelity depends
on the divisibility polarity, the inclusion of both initial terms and all
kernel offsets, and the rational scalar field.

## Evidence

The Lean theorem gives the equality and finite dimensionality together.
It uses the actual recurrence, the exact kernel of the suffix-output
map and the full rational span. [Question 4 proof](../D5/S1/Recurrence/DingDualIndicator/KernelRank.lean) · [Suffix-output kernel](../D5/S1/Recurrence/DingDualIndicator/SuffixOutput.lean) · [Source note](../Library/RegularSequences/ding2026metaautomatic.md)

## Triage

The typed Scribe resolution has kind `Proved` and names the full
Question 4 theorem. Its admission basis is `open-problem-resolution`
under #43837.

## ASSUMED-UNVERIFIED

The scoped source screen leaves the completeness of competing or subsequent
results and publication priority unverified.
