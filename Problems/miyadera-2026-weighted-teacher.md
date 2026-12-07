---
slug: miyadera-2026-weighted-teacher
bibkey: miyadera2026habit
doi: 10.48550/arXiv.2612.00079
url: https://arxiv.org/html/2612.00079v1#S8.Thmtheorem1
triage: theorem
motivation_gids:
  - D5/S1/Words/Forbidden/MiyaderaWeightedTeacher.result
---

# Eventual optimality for weighted teachers

## Problem

Conjecture 8.1 of Ryohei Miyadera's *A habit of a teacher*, arXiv:2612.00079v1,
quantifies over all nonnegative weights on positive integers that are
nonzero somewhere. For each weight it asks for a threshold after which
pattern (1) maximizes the expected number of correct guesses at every
length with a nonzero signed coordinate marginal.
[Conjecture 8.1](https://arxiv.org/html/2612.00079v1#S8.Thmtheorem1)

Let $K_n$ be the Boolean words of length $n$ with neither contiguous
TTT nor contiguous FFF and with positive surplus $d(q)=\#T(q)-\#F(q)$.
For each coordinate $i$, equation (2) takes the marginal
$D_i^w(n)=\sum_{q\in K_n} w(d(q))s(q_i)$, where $s(T)=1$ and
$s(F)=-1$. The expected score of any Boolean guess word $g$ is its
weighted sum of coordinate matches divided by $\sum_{q\in K_n}w(d(q))$.
If some marginal is nonzero then this denominator is positive. For
$n\ge 7$, pattern (1) guesses false at one-based positions 3 and $n-2$
and true elsewhere. Requiring $n\ge 7$ in the eventual claim is
equivalent to raising the threshold to at least seven.
[Setting](https://arxiv.org/html/2612.00079v1#S2) ·
[Weighted teachers](https://arxiv.org/html/2612.00079v1#S2.SS1) ·
[Equation (2)](https://arxiv.org/html/2612.00079v1#S2.E2) ·
[Pattern (1)](https://arxiv.org/html/2612.00079v1#S1.E1)

## Motivation

The conjecture asks whether the prescribed guessing rule survives
arbitrary nonnegative reweighting by the surplus of the answer key.

## Gap

The literature search recorded on the issue found no exact settlement in
the sources examined.
[Issue #38258](https://github.com/the-omega-institute/trureturing/issues/38258)

## Route

Fix $w(d)=2^{d^2}$. At length $n=3k+2$, a key with $f$ false
letters has $f+1$ true-letter gaps, each of length at most two. Thus
$n-f\le 2(f+1)$, so $f\ge k$. Equality forces each gap to have length
two, giving the unique maximum-surplus key $(TTF)^kTT$, of surplus
$k+2$. All other sampled keys have at least $k+1$ false letters and
surplus at most $k$. There are fewer than $2^{3k+2}$ other keys, so the
sum of their weights is below $2^{k^2+3k+2}<2^{(k+2)^2}$. The last
exponent exceeds the first by $k+2$.

For every $k\ge3$ the distinguished key has a false sixth letter and
pattern (1) has a true sixth guess. The distinguished key outweighs
the other keys combined, so $D_6^w(n)<0$. Changing just the sixth guess
to false changes the expected score by
$-D_6^w(n)/\sum_{q\in K_n}w(d(q))>0$. Given any proposed threshold $N$,
take $k=\max(N,3)$ to obtain an eligible length at or above $N$.

## Falsifier

A nonnegative sixth marginal or failure of the single-coordinate score
improvement for any $k\ge3$ would invalidate the corresponding step of
the proposed counterexample.

## Evidence

The Lean theorem proves the literal $\operatorname{Not}(\mathrm{claim})$.
Its proof checks the unique extremizer, the strict weight domination, the
negative marginal, the positive normalization, the improved score and
the contradiction at an arbitrary threshold. Its axiom closure contains
the three standard axioms propext, Classical.choice and Quot.sound.
[Lean result](../D5/S1/Words/Forbidden/MiyaderaWeightedTeacher.lean)

## Triage

The counterexample settles the universal assertion in Conjecture 8.1.
The paper's $k$-teacher statements concern the polynomial family $w(d)=d^k$.
[Weighted teachers](https://arxiv.org/html/2612.00079v1#S2.SS1) ·
[Section 8](https://arxiv.org/html/2612.00079v1#S8)

## ASSUMED-UNVERIFIED

Coverage of citing works and retrieval of the full Kohno preprint remain
unverified. Historical priority beyond the sources examined is open.
[Issue #38258](https://github.com/the-omega-institute/trureturing/issues/38258)
