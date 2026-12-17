---
slug: zhao-table-four-vincular-stack-a294790
bibkey: zhao2024vincular
doi: 10.1016/j.disc.2025.114834
url: https://arxiv.org/abs/2410.17057v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/VincularStack/VincularStackCatalan.result
---

# Zhao's Table 4 enumeration for the 1-32 and 12-3 stack

## Problem

For each positive integer $n$, count the permutations of length $n$ sorted by the
right-greedy stack avoiding $1\underline{32}$ and $\underline{12}3$ followed by
the ordinary increasing stack. Zhao reports sequence A294790 for this pair
and conjectures that the agreement continues in all sizes. The count is
$1+\sum_{k=1}^{n-1}(n-k)C_k$, where $C_k$ is the $k$-th Catalan number.
[Zhao, arXiv:2410.17057v1, Section 5, Table 4](https://arxiv.org/html/2410.17057v1#S5.T4)

## Motivation

The same numbers count permutations sorted by the classical 123 stack.
With input 2314, the vincular output is 3412 and the classical output is 4132.
Their sortable sets therefore differ. [Cerbai, Claesson and Ferrari, Theorem 5.9](https://arxiv.org/html/1907.08142#S5)

## Gap

The literature search for the exact pair, Zhao's arXiv identifier, the
formula, and A294790 found the classical enumeration and the conjecture
for the vincular pair. The two guards are different. The search precedes
the finite probe and the proof. [Preregistration](https://github.com/the-omega-institute/trureturing/issues/44759)

## Route

Let the first entry be $b$. Any sortable output ends with $b$ and is decreasing
before it. With $b>1$, the entries below $b$ form a 213-avoiding core. Cut the
increasing list of entries above $b$ into two intervals. Put the upper interval
immediately after $b$ and the lower interval immediately after $b-1$. A valid
input has a unique cut, recovered from the length of the initial interval, and
a unique core, recovered by deleting the entries above $b$. Conversely each
such cut and core gives a sortable input. If $b=1$, the only input is the
identity. Summing the Catalan-weighted counts over $b$ gives the formula.

## Falsifier

A positive $n$ with a different exact sorting count refutes the conjecture.
A permutation with a different acceptance result from its proposed block
description refutes the characterization. All permutations through length
nine agree with the description. [Finite comparison](https://github.com/the-omega-institute/trureturing/issues/44759#issuecomment-7757223209)

## Evidence

The exact theorem is `D5/S3/Combinatorics/VincularStack/ZhaoAscentEnumeration.result`.
Its positive-length hypothesis excludes the empty permutation. A finite
equivalence counts the inputs with each first entry. Value reflection uses
the existing Catalan enumeration of 231-avoiding permutations.
[Lean4Human proposition](https://lean4human.org/problems/L4H-20261215-060239-304F-ZhaoTwoVincularPatternsSortingClassEnumeration)

## Triage

Lean proves the exact formula for every positive length. The two-block
description also applies to lists of distinct natural numbers in any alphabet.
For permutations, each first value above one contributes a Catalan count
multiplied by the number of cuts in the larger entries. The first value one
contributes just the identity.

## ASSUMED-UNVERIFIED

The literature comparison verified the versioned arXiv paper. The search
did not establish publication priority or check the full journal edition.
