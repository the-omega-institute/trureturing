---
slug: moreira-versteegen-2026-question-9-4
bibkey: moreira2026growth
doi: 10.48550/arXiv.2612.30790
url: https://arxiv.org/abs/2612.30790v1
triage: theorem
motivation_gids:
  - D5/S3/Arith/Additive/MoreiraVersteegen/InfiniteAssembly.sourceWindowInf
---

# Moreira–Versteegen Question 9.4

## Problem

Joel Moreira and Leo Versteegen, *Growth rates for infinite sumsets in
sets with positive density*, arXiv:2612.30790v1, p. 17, ask whether every
divergent \(H:\mathbb N_{>0}\to\mathbb N_{>0}\) admits a set
\(A\subseteq\mathbb N_{>0}\) of lower Banach density one such that every
\(B,C\subseteq\mathbb N_{>0}\) with \(B\) infinite and \(B+C\subseteq A\)
satisfies Equation (2). They also ask the same question with \(B+C\)
replaced by \(\{b+c:b\in B,\ c\in C,\ b<c\}\).
[Question 9.4, p. 17](https://arxiv.org/pdf/2612.30790v1#page=17) ·
[Restricted sumset, p. 3](https://arxiv.org/pdf/2612.30790v1#page=3)

The lower Banach density is the limit of the infima over positive offsets
\(M\) of the proportions in the windows \([M+1,M+N]\). The window
proportions lie in \([0,1]\), so the limit equals one exactly when the
liminf equals one. Equation (2) uses the closed prefix \([1,N]\) and,
by nonnegativity of the quotient, is equivalent to

$$
\forall \varepsilon>0\ \forall K\in\mathbb N_{>0}\quad
\exists N\in\mathbb N_{>0},\quad
K\le N\ \land\ \frac{|C\cap[1,N]|}{H(N)}<\varepsilon.
$$

The quantifiers apply even when the lower limit of the quotient is
\(+\infty\). [Equation (2), p. 2](https://arxiv.org/pdf/2612.30790v1#page=2)

## Motivation

Question 9.4 asks whether an infinite first summand makes the obstruction
possible at density one. The stronger result concerns ordinary density
one and only requires the first summand to be infinite. The paper's
discussion of Hernández–Hetzel concerns simultaneous growth constraints
on both summands. [Preregistered question and route](https://github.com/the-omega-institute/trureturing/issues/46372) ·
[Source discussion, p. 2](https://arxiv.org/pdf/2612.30790v1#page=2)

## Gap

The proof needs an infinite family of shifts with a common intersection
of density one. Each individual shifted complement has density zero.
To control the union, bound the prefix density of the tail of the family
uniformly by a summable sequence of budgets.

## Route

For \(A\) of ordinary density one, set \(F(t)=|[1,t]\setminus A|=o(t)\).
For \(i\ge0\), let \(\eta_i=2^{-i-1}\). The real score \(F(t)-\eta_i t\)
tends to \(-\infty\), so it attains a maximum on the natural-number tail
starting after the previous shift, or at \(1\) for the first shift. Its
maximizer \(b_i\) gives
\(F(b_i+N)-F(b_i)\le\eta_iN\) for every \(N\). Put \(B=\{b_i:i\ge0\}\) and
\(C=\{c\in\mathbb N_{>0}:\forall i,\ b_i+c\in A\}\).

For fixed \(N\), sufficiently late shifted complements miss no points in
\([1,N]\) because their integer miss counts are less than one. The union
bound for indices \(i\ge m\) therefore gives a prefix miss proportion at
most \(\sum_{i\ge m}\eta_i=2^{-m}\). For each fixed \(m\), the proportion
of misses from the first \(m\) shifts tends to zero. Taking \(N\) to
infinity and then \(m\) to infinity gives \(C\) ordinary density one.
The strictly increasing shifts make \(B\) infinite, and \(B+C\subseteq A\).

If \(A\) has lower Banach density one, the offset-one window gives ordinary
density one because its count differs from the prefix count by at most
one. Fix \(H(N)=N\) for both variants. For every candidate \(A\), the
witnesses above give a quotient tending to one, so it is eventually
greater than \(1/2\). The restricted sumset is contained in the full
sumset for the same witnesses.

## Falsifier

Either variant would hold if every divergent \(H\), including the identity,
admitted a positive set \(A\) of lower Banach density one for which every
eligible pair satisfied Equation (2). At the identity, the constructed
pair for each \(A\) violates Equation (2) with \(\varepsilon=1/2\) in both
variants.

## Evidence

The reusable theorem is
D5/S3/Arith/Additive/MoreiraVersteegen/Question94.ordinary_density_one_sumset.
The source-facing declaration
D5/S3/Arith/Additive/MoreiraVersteegen/Question94.question_9_4
negates the disjunction of the full and restricted assertions, refuting
each separately. [Lean source](../D5/S3/Arith/Additive/MoreiraVersteegen/Question94.lean) ·
[Source note](../Library/SetFamilies/moreira2026growth.md#verified-locator)

## Triage

Both variants have negative answers with the same function \(H(N)=N\).
The reusable theorem works for every ordinary-density-one \(A\subseteq\mathbb N\)
and yields positive witnesses with an infinite \(B\) and a density-one \(C\).

## ASSUMED-UNVERIFIED

Publication priority outside the checked literature and repository
material remains unverified.
