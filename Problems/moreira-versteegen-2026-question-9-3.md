---
slug: moreira-versteegen-2026-question-9-3
bibkey: moreira2026growth
doi: 10.48550/arXiv.2612.30790
url: https://arxiv.org/abs/2612.30790v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Probability/FiniteLovaszLocalLemma.lovasz_local_lemma_symmetric_finite
---

# Moreira–Versteegen Question 9.3

## Problem

Joel Moreira and Leo Versteegen, *Growth rates for infinite sumsets in
sets with positive density*, arXiv:2612.30790v1, p. 16, Question 9.3.

> Is it true that for every function \(H\colon\mathbb N\rightarrow\mathbb N\)
> such that \(H\rightarrow\infty\) and every \(\varepsilon>0\) there exists
> \(k\in\mathbb N\) and a set \(A\) with \(d_{*}(A)=1-\varepsilon\) such
> that whenever \(B+C\subset A\), for sets \(B,C\subset\mathbb N\) and
> \(|B|=k\) the set \(C\) satisfies (2)?

For each real \(\varepsilon>0\), the following holds exactly when
\(\varepsilon\le1\). There is a positive integer \(k\) such that for
every divergent \(H:\mathbb N_{>0}\to\mathbb N_{>0}\) there is a single
\(A\subseteq\mathbb N_{>0}\) with the following two properties.

$$
\lim_{N\to\infty}\inf_{M\ge1}
\frac{|A\cap\{M+1,\ldots,M+N\}|}{N}=1-\varepsilon.
$$

$$
\forall B,C\subseteq\mathbb N_{>0},\qquad
(|B|=k\ \land\ B+C\subseteq A)
\ \Longrightarrow\
\left(
\forall \delta\in\mathbb R_{>0},\
\forall K\in\mathbb N_{>0},\
\exists N\in\mathbb N_{>0},\
K\le N\ \land\ \frac{|C\cap[1,N]|}{H(N)}<\delta
\right).
$$

The window-density limit gives the source lower Banach density
\(d_*(A)=1-\varepsilon\).
The second condition expresses equation (2) by requiring the nonnegative
real ratio to be arbitrarily small at arbitrarily late positive indices.
The shift count includes both endpoints of \([1,N]\).
For \(\varepsilon>1\), the density requested in the printed question
is negative and the witness is impossible.
[Equation (2), p. 2](https://arxiv.org/pdf/2612.30790v1#page=2) ·
[Question 9.3](https://arxiv.org/html/2612.30790v1#S9.Thmtheorem3)

## Motivation

Theorem 1.3 gives a two-point obstruction at lower Banach density \(1/2\).
The authors explain before Question 9.3 that for \(d_*(A)>1/2\) the
intersection of two translates has positive lower Banach density,
so it fails (2) for \(H(N)=N\). They ask whether increasing the size
of the finite summand permits higher density.

## Gap

The finite symmetric Lovász local lemma supplies simultaneous avoidance
under its probability, degree and joint independence hypotheses.
The translate-dependent event family enforces finite hits. Exact quotas
and aligned stages extend those hits to a uniform density bound and
cofinal shift estimate. [Issue #46349](https://github.com/the-omega-institute/trureturing/issues/46349)

## Route

Choose \(L\ge2\) with \(\varepsilon L\ge1\), then \(k\ge1\) such that
\(e(1-1/L)^k(Lk^2+1)\le1\). Such \(k\) exists by exponential decay at
fixed \(L\). On each cell \(I_j=[jL,(j+1)L)\cap\mathbb N_0\), set
the quota \(r_j=\lfloor\varepsilon(j+1)L\rfloor-\lfloor\varepsilon jL\rfloor\),
which lies in \([1,L]\). For a finite cell union \(S\), choose one
independent uniform point per cell. A translate \(B+c\subseteq S\)
occupying \(s_j\) points in cell \(j\) has miss probability
\(\prod_j(1-s_j/L)\le(1-1/L)^k\), since \(\sum_j s_j=k\).
Distinct shifts are adjacent when their translates share a cell.
Each cell meets at most \(Lk\) shifts, by the finite image of
\((y,b)\mapsto y-b\) for \(y\in I_j\) and \(b\in B\). Since a translate
touches at most \(k\) cells, the graph has degree at most \(Lk^2\).
The rectangle probability factors against any conjunction of nonneighbor
events. The local lemma gives a tuple meeting every contained translate.
Extend each chosen point to the exact quota.

Decode the first coordinate of Nat.unpair of the stage index so that
each \(k\)-point pattern recurs cofinally. Choose aligned endpoints
with \(t_0=0\) and \(H(t_{m+1})\ge(m+1)(t_m+1)\). Divergence suffices for
these choices for nonmonotone \(H\). Take the complement of all stage
deletions. Each cell belongs to one stage. The complete-cell prefix
deletion count is \(\lfloor\varepsilon jL\rfloor\), and the survivor
count discrepancy on each length-\(N\) interval is at most \(2L+1\).

At a matching stage, put \(N=t_{m+1}\) and \(b=\max B\). Each compatible
\(c\in C\cap[1,N]\) has \(c<t_m\) or \(c\ge N-b\). Otherwise the
translate lies wholly inside the stage and meets a deletion. This
gives at most \(t_m+b+1\) shifts, counting the closed endpoint \(N\).
The ratio is at most \((b+1)/(m+1)\). Recurrence lets the endpoint
reach any prescribed threshold while this bound lies below any given
positive tolerance.

The assembly extends the positive-natural function \(H\) at zero by
\(H(1)\), and restricts its witness \(A\) to positive integers.
The source windows are exactly the half-open intervals
\([M+1,M+1+N)\) in the assembly, with \(M,N\) positive. Their
counts are preserved by restriction. Uniform convergence of the
interval densities gives convergence of the infima to \(1-\varepsilon\).
The shifts and denominators agree at every positive test index.

## Falsifier

For a fixed feasible positive \(\varepsilon\), a refutation of the
uniform assertion would give, for every positive \(k\), a divergent
\(H\) such that every candidate \(A\) of the required density admits a
compatible pair \(B,C\) whose ratio stays at least some \(\delta>0\)
for all \(N\) beyond some positive threshold.

The proof requires finite-stage hits with exact quotas and joint
independence, recurrence of every pattern at arbitrarily late stages,
exhaustion by aligned stages, uniform count discrepancy across stage
boundaries, and the inclusive right endpoint in the shift estimate.

## Evidence

The finite-stage declaration is
`D5/S3/Arith/Additive/MoreiraVersteegen/FiniteStage.finite_cell_translates_hit`.
The source-facing declaration is
`D5/S3/Arith/Additive/MoreiraVersteegen/InfiniteAssembly.question_9_3`.
Its density uses `sourceIntervalDensity` and `sourceWindowInf`.
It expresses (2) using `MoreiraVersteegen.sourceGrowthZero`,
and its proof consumes the finite-stage declaration.
[Lean source](../D5/S3/Arith/Additive/MoreiraVersteegen/InfiniteAssembly.lean) ·
[Source note](../Library/SetFamilies/moreira2026growth.md#verified-locator)

## Triage

The feasible positive-epsilon range \(0<\varepsilon\le1\) is proved.
At \(\varepsilon=1\), the empty set suffices. The construction chooses
\(k\) from \(\varepsilon\) before applying any divergent \(H\) and
establishes uniform interval convergence internally. The optimal
numerical dependence of \(k\) on \(\varepsilon\) is open.
Question 9.4 asks about density one with an infinite first summand.

## ASSUMED-UNVERIFIED

Publication priority outside the checked literature and repository
material remains unverified.
