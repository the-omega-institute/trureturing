---
slug: sagan-sundaram-2026-question-2-5
bibkey: sagansundaram2026orderedsetpartitions
doi: 10.48550/arXiv.2506.23355
url: https://arxiv.org/pdf/2506.23355v3#page=9
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Geometry/Permutohedra/OrderedPartitions.mergesAdjacent_iff
---

# Sagan and Sundaram’s Question 2.5

## Problem

Bruce E. Sagan and Sheila Sundaram ask in Question 2.5, “Does one of these
two results about the Möbius function imply the other?” Issue #44122 is
the preregistration referenced by the local record. [arXiv:2506.23355v3, §2, p. 9](https://arxiv.org/pdf/2506.23355v3#page=9) ·
[#44122](https://github.com/the-omega-institute/trureturing/issues/44122)

Fix an integer $d\ge1$. For each $m\ge1$, let $o_m$ and $u_m$ be the
bottom-to-top Möbius numbers of the ordered and unordered
$d$-divisible partition posets on $[dm]$, each with a freshly adjoined
bottom. Every block size is a multiple of $d$. Ordered coarsening merges
adjacent blocks and unordered coarsening merges arbitrary blocks. Let
$A_m$ and $B_m$ count permutations of $[dm]$ and $[dm-1]$, respectively,
with exact descent set $\{d,2d,\ldots,(m-1)d\}$. The assertion for this
fixed $d$ is

$$
\bigl(\forall m\ge1,\ o_m=(-1)^m A_m\bigr)
\quad\Longleftrightarrow\quad
\bigl(\forall m\ge1,\ u_m=(-1)^m B_m\bigr).
$$

## Motivation

The two formulas count permutations with the same prescribed descent
positions in lengths differing by one. The frozen ordered-partition
model characterizes adjacent merges by inclusion of cumulative cuts.
The maximum label gives a way to match the ordered partition cuts with
cuts of exact-descent permutations. [Adjacent merge theorem](../D5/S3/Combinatorics/Geometry/Permutohedra/OrderedPartitions.lean) ·
[Formula sources and signs](../Library/PermutationPatterns/sagansundaram2026orderedsetpartitions.md)

## Gap

The literature gives the individual identities. The reciprocal and
negative-logarithm series already yield the recurrence for the Möbius
numbers by differentiation. A finite proof of the implications needs a
matching recurrence for the signed permutation counts and a way to
recover either family of identities from the other. [Classical series and literature check](../Library/PermutationPatterns/sagansundaram2026orderedsetpartitions.md)

## Route

The upper intervals of a genuine $k$-block partition are Boolean of rank
$k-1$ in the ordered case and ordinary partition lattices on $k$ labels
in the unordered case. The Möbius sum from the fresh bottom therefore
assigns weights $(-1)^k$ and $(-1)^k(k-1)!$, respectively. Cut an ordered
partition after the block containing $dm$. A prefix of size $dj$ has
$\binom{dm-1}{dj-1}$ choices of remaining labels. Ordering the blocks
of an unordered prefix with the distinguished block last gives the
factorial in its weight. Relabeling the prefix and suffix gives

$$
o_m=\sum_{j=1}^m\binom{dm-1}{dj-1}u_j o_{m-j}.
$$

In a permutation counted by $A_m$, the maximum is at a position $dj$.
Delete it and standardize the prefix and suffix to obtain the
permutations counted by $B_j$ and $A_{m-j}$. The inverse inserts an
ascent into the maximum and a descent out of it whenever the respective
neighbor exists. The same binomial coefficients occur and the signs
multiply since $j+(m-j)=m$. With $o_0=A_0=1$, the term $j=m$ contributes
$u_m$ on the Möbius side and $(-1)^m B_m$ on the permutation side.
Strong induction solves for the unordered identity from the ordered
family, and determines the ordered family from the unordered identity.

## Falsifier

For a fixed $d\ge1$, an all-positive-index identity on one side
together with a failure at any positive index on the other would refute
the corresponding implication. At $m=1$ both counts are one and both
Möbius numbers are $-1$. The terminal cut must give a suffix of
weight one even in this case.

## Evidence

The settling declaration is SaganSundaram.question_2_5_exact. Its
positive block size is fixed outside the biconditional, and each side
quantifies over all positive indices. The proof derives the two
recurrences from the partition and permutation constructions. The
Scribe attaches the Proved claim to that theorem. [Lean theorem](../D5/S3/Combinatorics/Partitions/SaganSundaramMobiusEquivalence.lean) ·
[Scribe source](../Blueprint/D5/S3/Combinatorics/Partitions/SaganSundaramMobiusEquivalence.scribe.cs)

## Triage

- **Tier 1.** This is a named question in the 2026 arXiv v3, with
  established formulas on both sides and a direct finite route through
  the maximum cuts. The bounded literature check found no explicit
  answer to the implication question in the five full texts screened.
  [Question 2.5](https://arxiv.org/pdf/2506.23355v3#page=9) ·
  [Literature check](../Library/PermutationPatterns/sagansundaram2026orderedsetpartitions.md)
- **Proved.** The finite recurrences give both implications for all
  positive block sizes, including $d=1$ with the fresh-bottom convention.
  At $d=1$ the ordered sign follows from $\exp(-x)$ and the unique
  decreasing permutation. For $m>1$ the unordered number and count both
  vanish.

## ASSUMED-UNVERIFIED

Publication priority for the finite proof and the status of any later
revision or erratum remain unverified. The live body and status of
#44122 and its timing relative to the first probe require independent
confirmation. [Preregistration #44122](https://github.com/the-omega-institute/trureturing/issues/44122)
