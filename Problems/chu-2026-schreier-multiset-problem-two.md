---
slug: chu-2026-schreier-multiset-problem-two
bibkey: chu2026schreiermultisets
doi: 10.5281/zenodo.19949535
url: https://math.colgate.edu/~integers/aa53/aa53.pdf
triage: theorem
motivation_gids:
  - D5/S1/Recurrence/ChuSchreierMultisetRecurrenceQTwo.result
---

# Chu et al. Problem 2 on fixed-multiplicity Schreier multisets

## Problem

> Problem 2. For $(s,p,q)\in\mathbb{N}^3$, find the recurrence for
> $(|A^{(s)}_{p,q,n}|)_{n=1}^{\infty}$.

The positive-integer statement is on printed page 20, Section 5.
[Journal statement](https://math.colgate.edu/~integers/aa53/aa53.pdf#page=20) ·
[Versioned preprint](https://arxiv.org/html/2509.05158v1#S5.Thmthm1) ·
[August restatement](https://arxiv.org/html/2608.18874v1#S7)

For positive $s,p,q,n$, the ground multiset contains $s$ copies of each integer
from $1$ through $n-1$ and one copy of $n$. The family $A^{(s)}_{p,q,n}$
consists of its submultisets $F$ containing $n$ with $p|F|\le q\min F$.
Cardinality counts multiplicity inside $F$. The sequence term counts each
distinct admissible submultiset once.

## Motivation

The frozen item 1 treats $s=2,p=1,q=2$ for the same multiset family.

## Gap

The bounded literature check found no settlement of this assertion in the
sources searched. It checked the journal and preprint, the August restatement
of the fixed-multiplicity question, and repository problems, issues and pull
requests. [#41878](https://github.com/the-omega-institute/trureturing/issues/41878)

## Route

Put $d=q+ps$ and $w_j=q+pj$ for $0\le j\le s$. For an admissible
$F$, put $t=\lceil p|F|/q\rceil$ and $r=qt-p|F|$. The multiplicities at
$t,\ldots,n-1$ become parts $w_j$ in their original order. Their sum is
$q n-p-r$ with $0\le r<q$. A list of length $L$ locates its digits at
$n-L,\ldots,n-1$ and restores the single $n$. Its total recovers the same
ceiling and tag.

If $c_m$ counts these ordered compositions, then
$a_n=\sum_{r=0}^{q-1}c_{qn-p-r}$ with $a_0=0$, $c_0=1$, and $c_m=0$ at
negative indices. At positive $m$, the first part gives
$c_m=\sum_{j=0}^{s}c_{m-w_j}$.

The integer companion matrix $M$ has first row entries indexed from $0$ that
equal one exactly at $w_j-1$, ones on the subdiagonal, and zeros elsewhere.
Set $D(X)=\det(I-XM^q)$. Its constant coefficient is one and its degree
is at most $d$. The companion-vector identity, geometric sum and adjugate
give divisibility of $D(X^q)$ by $1-\sum_jX^{w_j}$. The degree bound on the
quotient gives
$a_n=-\sum_{i=1}^d D_i a_{n-i}$ for $n>d$ and also for $n=d$ with the zero
extension.

## Falsifier

An admissible multiset count that disagrees with the initial-value formula
or the determinant recurrence at a stated index falsifies the corresponding
identity.

## Evidence

The implementation declaration is `D5/S1/Recurrence/SchreierMultisets/ChuSchreierMultisetProblemTwo.problem2_positive`.

The live combinatorial step is the bijection between the original
submultisets and the tagged compositions. The matrix step uses the same
weights and the composition law to certify the determinant recurrence for
the entire positive parameter domain.

## Triage

Tier 1 external published assertion. [Preregistration #41878](https://github.com/the-omega-institute/trureturing/issues/41878)

## ASSUMED-UNVERIFIED

Exhaustive forward-citation coverage and publication priority are unverified.
The index services available to the preregistration returned 403, 404 or 429
for part of the search.
