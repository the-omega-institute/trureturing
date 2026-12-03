---
slug: nadler-2026-bounded-jump-finite-state
bibkey: nadler2026adjacency
doi: 10.48550/arXiv.2610.02526
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Nadler/NadlerFiniteState.count_eq
---

# Finite-state enumeration of bounded-jump pattern avoiders

## Problem

Nathaniel Nadler asks which classical patterns admit a finite-state description for fixed jump
bound $m$. He also asks whether bounded-jump permutations with longest increasing subsequence
of length at most $k-1$ can be counted in $f(m,k)n^{O(1)}$ time for fixed positive $m$ and $k$.
The adjacent entries of each permutation differ in absolute value by at most $m$.
[Nadler v1, §9.2](https://arxiv.org/html/2610.02526v1#S9.SS2)

## Motivation

An automaton independent of the permutation length permits exact enumeration by a finite
transition recurrence for any fixed forbidden list.

## Gap

The paper's active-profile construction treats $123$. Its Section 9.2 asks about arbitrary
classical patterns and fixed-parameter counting for the increasing pattern. The literature
and library search described in the research issue found no exact settlement.
[Preregistration #38795](https://github.com/the-omega-institute/trureturing/issues/38795)

## Route

Index a word by permutation values. At each value record the signed jump to its successor,
using zero at the terminal. Enforce a single successor path and forbid patterns by comparing
value order along that path. Boolean tracks encode point and set quantification, and finite
subset construction eliminates tracks under existential quantification.

## Falsifier

A bounded-jump avoiding permutation whose code is rejected, an accepted word without a
unique preimage, or a length at which the recurrence disagrees with the class cardinality
would falsify the correspondence.

## Evidence

`successorCodeEquiv` identifies the source permutations with valid words. For each jump bound
and finite forbidden list, `automaton` computes a single DFA for all lengths.
`acceptedWordsEquiv` gives the lengthwise correspondence, and `count_eq` gives the exact
permutation count. `table_binary_bound` bounds the binary magnitude of each state's suffix
count. The empty word represents the empty permutation when that permutation avoids the list.

## Triage

The finite-state construction and exact count are proved for every fixed finite list of
classical patterns. The singleton increasing pattern of length $k$ gives the LIS class for
$k\ge 1$. For a fixed automaton, the recurrence makes linearly many additions in $n$ and each
counter has $O(n+1)$ bits. This gives $O(f(m,k)(n+1)^2)$ bit time with ordinary binary addition.
The paper's separate state-minimization question remains open here.

## ASSUMED-UNVERIFIED

The literature search is bounded. The bit-time estimate uses the stated arithmetic model
and is derived from the recurrence and the proved counter bound.
