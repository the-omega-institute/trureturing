---
slug: moreira-versteegen-2026-question-9-5
bibkey: moreira2026growth
doi: 10.48550/arXiv.2612.30790
url: https://arxiv.org/abs/2612.30790v1
triage: theorem
motivation_gids:
  - D5/S3/Arith/Additive/MoreiraVersteegen/InfiniteAssembly.sourceGrowthZero
---

# Moreira–Versteegen Question 9.5

## Problem

Joel Moreira and Leo Versteegen, *Growth rates for infinite sumsets in
sets with positive density*, arXiv:2612.30790v1, p. 17, Question 9.5.

> Is there a partition \(\mathbb N=A_1\cup A_2\) so that whenever \(A_i\)
> contains a sumset \(B+C\) and \(|B|=2\), then \(C\) satisfies (2)?

For every prescribed \(H:\mathbb N_{>0}\to\mathbb N_{>0}\) with
\(H(N)\to\infty\), seek one two-coloring of the positive integers such that
for both colors and all positive sets \(B,C\), if \(|B|=2\) and the
full sumset \(B+C=\{b+c:b\in B,c\in C\}\) has that color, then
\(\liminf_{N\to\infty}|C\cap[1,N]|/H(N)=0\). The nonnegative real quotient
has lower limit zero exactly when

$$
\forall \delta\in\mathbb R_{>0}\ \forall K\in\mathbb N_{>0},\quad
\exists N\in\mathbb N_{>0},\quad K\le N
\ \land\ \frac{|C\cap[1,N]|}{H(N)}<\delta.
$$

The prefix \([1,N]\) includes both endpoints. The Lean coloring has domain
\(\mathbb N_0\), and its positive fibers give the source partition.
[Question 9.5, p. 17](https://arxiv.org/pdf/2612.30790v1#page=17) ·
[Theorem 1.3 and Equation (2), p. 2](https://arxiv.org/pdf/2612.30790v1#page=2)

## Motivation

Theorem 1.3 first fixes \(H\) and then supplies a syndetic set with maximal
gap two whose contained full sumsets with two elements in the first
summand obey (2). The paragraph preceding Question 9.5 uses shifts of
this set to obtain a three-coloring. This context supplies the dependence
on \(H\) left implicit in the question.
[Issue #46382](https://github.com/the-omega-institute/trureturing/issues/46382)

## Gap

The two-color construction needs stages that handle every positive
gap cofinally and a margin that keeps both translated points in the
designated stage through the test index. The reverse quantifier order
needs a divergent \(H\) and a monochromatic witness for every fixed
coloring.

## Route

Let \(d_k=1+(\operatorname{unpair}(k))_1\), so every positive gap occurs
cofinally. Set \(T_0=0\), choose \(N_k>T_k\) with
\(H(N_k)\ge(k+1)(T_k+1)\), and set \(T_{k+1}=N_k+k+1\).
Divergence supplies each test index. On \((T_k,T_{k+1}]\), color \(x\)
by the parity of \(\lfloor x/d_k\rfloor\). Stages with gap one contain
consecutive positive integers, so both colors occur.

For \(B=\{a,b\}\) with \(a<b\), take a stage with \(d_k=b-a\) and
\(b\le k+1\). Every \(c\) with \(T_k<c\le N_k\) puts both \(a+c\) and
\(b+c\) in the stage, since \(b+c\le N_k+b\le T_{k+1}\). The floor
quotients differ by one, so the sums have opposite colors. Thus for
monochromatic \(B+C\), the count \(|C\cap[1,N_k]|\) is at most \(T_k\)
and the quotient is strictly below \(1/(k+1)\). Since \(N_k>T_k\ge k\)
and matching stages recur cofinally, any tolerance and cutoff are met.

For a fixed coloring, there are infinitely many equal adjacent pairs
or the coloring eventually alternates, giving infinitely many equal
pairs at gap two. Select a color \(i\) with infinitely many such pairs
at the chosen gap \(d\). Take \(B=\{1,1+d\}\) and let \(C\) consist of
the positive shifts that give color \(i\) at both sums. The count
\(q(N)=|C\cap[1,N]|\) diverges because every finite subset of the
infinite \(C\) lies in some prefix. Taking \(H(N)=1+q(N)\) gives a
divergent \(H\) with \(q(N)/H(N)\to1\).

## Falsifier

The positive assertion would fail if some divergent \(H\) gave, for
every two-coloring, a monochromatic sumset with \(|B|=2\) whose quotient
stayed above a positive bound on a tail. In the construction, the
inclusive endpoint requires that \(c=N_k\) still puts \(b+c\) in the
same stage when \(b=k+1\). For the reverse order, the quotient tending
to one supplies a tail bound above \(1/2\), which defeats (2).

## Evidence

The declaration
`D5/S3/Arith/Additive/MoreiraVersteegen/TwoColor.question_9_5`
gives the coloring for a prescribed divergent \(H\). The declaration
`D5/S3/Arith/Additive/MoreiraVersteegen/TwoColor.question_9_5_fixed_coloring_fails`
gives the divergent \(H\), the monochromatic witness, the failure of
(2), and convergence of the quotient to one. Both use
`MoreiraVersteegen.sourceGrowthZero` from `InfiniteAssembly`.
[Lean source](../D5/S3/Arith/Additive/MoreiraVersteegen/TwoColor.lean) ·
[Blueprint Scribe](../Blueprint/D5/S3/Arith/Additive/MoreiraVersteegen/TwoColor.scribe.cs) ·
[Source note](../Library/SetFamilies/moreira2026growth.md#verified-locator)

## Triage

Question 9.5 is a first-tier question stated in the paper's closing
section. The answer is affirmative for each prescribed divergent \(H\),
including nonmonotone \(H\). The fixed-coloring result rules out one
coloring for all divergent \(H\), even when the witness uses a gap of
one or two.

## ASSUMED-UNVERIFIED

Publication priority outside the checked versioned source and repository
material remains unverified. [Issue #46382](https://github.com/the-omega-institute/trureturing/issues/46382)
