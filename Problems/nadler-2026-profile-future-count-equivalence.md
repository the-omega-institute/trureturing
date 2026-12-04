---
slug: nadler-2026-profile-future-count-equivalence
bibkey: nadler2026adjacency
doi: 10.48550/arXiv.2610.02526
url: https://arxiv.org/html/2610.02526v1#S9.SS1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Nadler/NadlerProfiles.paper_bounded_equivalence_iff
---

# Future-count equivalence of Nadler's active profiles

## Problem

In §9.1 of *123-Avoiding permutations with an adjacency constraint*, Nathaniel Nadler writes,
“It is possible that two different profiles always have identical future behavior and could thus be
merged without changing the resulting counting sequence.” For every positive radius $m$, does
equality of all future walk counts force equality of two realizable profiles, including the dead
state? A walk contributes once per sequence of legal insertion sites, and the length-zero count is
one. [Nadler v1, §9.1](https://arxiv.org/html/2610.02526v1#S9.SS1)

## Motivation

The equality classes determine which states can be merged by equality of their own future counts
in the paper's transfer construction.

## Gap

The source characterizes and counts realizable profiles and gives their transition recurrence.
It leaves future-count equivalence open. The bounded literature and library search recorded
at preregistration found no matching result. [Preregistration #38787](https://github.com/the-omega-institute/trureturing/issues/38787)

## Route

The count prefix through time $m$ recovers the lengths of the initial segments below thresholds
$m,m-1,\ldots,1$. The site contributions are monotone in the first differing threshold length,
and the front site gives strictness. The lengths recover the running maxima and, when the last
maximum repeats, the final minimum excluded deficit.

## Falsifier

Two distinct realizable profiles at the same positive radius with equal counts through time $m$
would falsify the bounded recovery result.

## Evidence

`paper_bounded_equivalence_iff` proves that count agreement through time $m$ is equivalent to list
equality under `PaperProfile`. Agreement at all times implies agreement through $m$, and equal
lists give equal counts at every time. The model follows Definitions 2–4 and Theorem 2.
Realization at permutation length $m+1$ and the state count come from Theorem 2 and Corollary 4
of the paper. [Literature note](../Library/PermutationPatterns/nadler2026adjacency.md)

## Triage

Tier 2 in the preregistration. The proof establishes singleton future-count classes, so the quotient
has the source's $2^{m+1}-m-1$ states. For $m\ge 2$, the singleton deficits $1$ and $0$ first
differ at time $m$. At radius one, the dead state and singleton deficit $0$ first differ at time
one. The minimum dimension of an arbitrary linear representation of the scalar counting sequence remains
open here.

## ASSUMED-UNVERIFIED

The literature search is bounded. The correspondence between the Lean list model and the paper's
permutation construction rests on the cited source results.
