---
slug: chu-2026-schreier-multiset-item-4
bibkey: chu2026schreiermultisets
doi: 10.5281/zenodo.19949535
url: https://math.colgate.edu/~integers/aa53/aa53.pdf
triage: theorem
motivation_gids:
  - D5/S1/Recurrence/ChuSchreierMultisetRecurrenceQTwo.result
---

# Chu et al. Schreier-multiset recurrence, item 4

## Problem

> Item 4. $(|A^{(2)}_{1,5,n}|)_{n=1}^{\infty}$ with
> $a_n=5a_{n-1}-10a_{n-2}+10a_{n-3}-4a_{n-5}+a_{n-6}+a_{n-7}$.

This is the recurrence in Section 5 of the journal, printed page 20.
[Journal statement](https://math.colgate.edu/~integers/aa53/aa53.pdf#page=20) · [Versioned preprint](https://arxiv.org/html/2509.05158v1#S5.I1.i4)

For positive $s,p,q,n$, the ground multiset contains $s$ copies of each integer
from $1$ through $n-1$ and one copy of $n$. The family $A^{(s)}_{p,q,n}$
consists of its submultisets $F$ containing $n$ with $p|F|\le q\min F$.
Cardinality counts multiplicity inside $F$. The sequence term counts each
distinct admissible submultiset once.

Here $(s,p,q)=(2,1,5)$. The first index with all displayed terms in the
positive-index sequence is $n=8$, and the equation holds for every
$n\ge 8$.

## Motivation

The frozen item 1 treats $s=2,p=1,q=2$ for the same multiset family.

## Gap

The bounded literature check found no settlement of this assertion in the
sources searched. It checked the journal and preprint, the August restatement
of the fixed-multiplicity question, and repository problems, issues and pull
requests. [#41878](https://github.com/the-omega-institute/trureturing/issues/41878)

## Route

The proof uses the tagged composition count for the original family.
For the printed lags, write $D_i(X)=1-\sum_j\ell_jX^j$. The polynomial
$D_i(X^q)\sum_{r=0}^{q-1} X^r$ is divisible by $1-\sum_{j=0}^2 X^{q+pj}$.
The quotient has degree at most 32, so its coefficient at $5n-1$
vanishes throughout the stated range. Coefficient extraction gives
the printed equation. [Problem 2](chu-2026-schreier-multiset-problem-two.md)

## Falsifier

A positive-index count violating the equation at any $n\ge 8$ falsifies the claim.

## Evidence

The implementation declaration is `D5/S1/Recurrence/SchreierMultisets/ChuSchreierMultisetProblemTwo.item4_positive`.

The certificate is an integer polynomial identity checked by Lean.
The composition bijection and coefficient extraction give an equation for
all the stated indices.

## Triage

Tier 1 external published assertion. [Preregistration #41878](https://github.com/the-omega-institute/trureturing/issues/41878)

## ASSUMED-UNVERIFIED

Exhaustive forward-citation coverage and publication priority are unverified.
The index services available to the preregistration returned 403, 404 or 429
for part of the search.
