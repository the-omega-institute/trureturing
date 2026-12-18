---
slug: marchwicki-2026-question-5-1
bibkey: marchwicki2026centrecantorval
doi: null
url: https://arxiv.org/abs/2612.25562v1
triage: theorem
motivation_gids:
  - D5/S3/Topology/Measures/MarchwickiCentreGap.result
---

# Marchwicki's Question 5.1 on Cantorval centre gaps

## Problem

For a central Cantor set $C$ whose difference $C-C$ is a Cantorval,
does $m_n<r_n$ for all sufficiently large $n$ imply
$0\in\operatorname{int}(C-C)$? Here $r_n$ is the tail after the
$n$-th term $x_n$ of the normalized fast-convergent series and $m_n$
is the running minimum of $x_i-r_i$.
[Question 5.1](https://arxiv.org/html/2612.25562v1#S5.Thmtheorem1)

### Formal reading

| Source clause | Lean representation |
| --- | --- |
| Central Cantor set | $C$ is the achievement set of a positive summable real sequence of total one with $x_n>r_n$ for every $n$, by the identification in Section 1.3. |
| The tail and running minimum | The indices begin at zero, $r_n=\sum_{j\geq 0}x_{n+1+j}$, and the minimum runs over $0\leq i\leq n$. |
| Achievement set | Actual HasSum values of subseries on arbitrary subsets of the original indices. |
| $C-C$ is a Cantorval | Nonempty interior and failure to be a finite union of intervals. This is the paper's equivalent criterion by Sections 1.1 and 1.4, using the doubled sequence and translation. |
| Eventual strictness | $\exists N\,\forall n\ge N,\ m_n<r_n$. |
| Centre conclusion | $0\in\operatorname{int}(C-C)$. |

The interval predicate uses order-connected subsets of the real line.
For a compact subset of the line, a finite union of such pieces is also
a finite union of closed intervals. Each piece's closure lies in the
compact set and is a closed interval when the piece is nonempty.
[Source definitions](https://arxiv.org/html/2612.25562v1#S1)

## Motivation

The necessary condition in Theorem 3.1 concerns individual term gaps and
tails. The converse would use those same quantities to control interior
near zero.

## Gap

The normalized sequence with repeated two-term blocks proportional to
$15,11$ and ratio $1/9$ satisfies the strict inequality at every index.
Its difference is a Cantorval with gaps accumulating at zero.

## Route

Put $q=1/9$. At indices $2n,2n+1$, the sequence terms are
$(60/13)q^{n+1},(44/13)q^{n+1}$. In units of $q^{n+1}$ their tails
are $57/13,1$. The smaller term-minus-tail gap $3/13$ occurs at
$2n$ and bounds the running minimum at both indices.

The difference is $(4/117)K$, where $K$ consists of the
exponent-zero series with signed digits $15\varepsilon+11\eta$ and
$\varepsilon,\eta\in\{-1,0,1\}$. The digit bound makes the series map
continuous and $K$ compact. Prefixing a digit with the required
residue modulo nine shows that the closed set $qK+\mathbb Z$ is closed
under multiplication by $q$. It contains the integers and hence the
grids with denominators $9^n$. Baire applied to the integer translates
then gives nonempty interior.

All two-digit prefixes $9d_0+d_1$ are at most 40 or at least 47.
The tail bound excludes $(173/36,175/36)$ from $K$. A point of $K$
with norm less than $3/4$ has first digit zero, so the gap persists under
each shrink by $q$. The point $(29/6)q^{n+1}$ separates the points
$4q^{n+1}$ and $4q^n$ of $K$. This gives both the failure of interior
at zero and the failure of every finite interval union.

## Falsifier

A failed normalization, a nonpositive fast-convergence gap, a failed
eventual strict inequality, or a different topology of the actual
infinite difference would invalidate the proposed witness.

## Evidence

The closed declaration `D5/S3/Topology/Measures/MarchwickiCentreGap.result`
proves the literal negation of `claim`. The finite prefix certificate
is consumed by the proof of the gap at every scale. The infinite
difference identity uses both directions of the Boolean selection
correspondence with summable series.
[Lean source](../D5/S3/Topology/Measures/MarchwickiCentreGap.lean) · [Issue #45315](https://github.com/the-omega-institute/trureturing/issues/45315)

## Triage

### What the settlement shows

The refutation proves that the running minimum can be small at every
index while the signed-digit geometry leaves whole gaps at every scale.
Even the all-index version of the proposed sufficient condition fails.
Theorem 3.1's necessary implication still applies. The source's
sufficient criteria for a finite union of intervals and for Cantorval
examples retain their stated hypotheses. [Refutation](../D5/S3/Topology/Measures/MarchwickiCentreGap.lean) · [Theorem 3.1](https://arxiv.org/html/2612.25562v1#S3.Thmtheorem1)

## ASSUMED-UNVERIFIED

Broader publication priority is unverified. [Literature note](../Library/Analysis/marchwicki2026centrecantorval.md)
