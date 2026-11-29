---
slug: pain-2026-cubic-permutation-maximum
bibkey: pain2026cubicmaximum
doi: 10.5281/zenodo.24472869
url: https://math.colgate.edu/~integers/aa125/aa125.pdf
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/PermutationOptimization/PainCubicMaximum.result
---

# Pain’s cubic maximum over the symmetric group

## Problem

For every $n\ge2$, show that some $1\le s\le\lfloor n/2\rfloor$ satisfies
\[
  \forall \sigma\in S_n,\quad
  \sum_{i=1}^{n}(i-\sigma(i))^3\le
  \sum_{i=1}^{n}(i-\sigma_{n,s}(i))^3,
  \qquad \sigma_{n,s}=(s+1,\ldots,n,s,\ldots,1).
\]
For $n=1$ the sole permutation has score zero. The assertion appears in
§3.1, pp. 6–7, of Jean-Christophe Pain’s *Maxima of Partial Sums over the
Symmetric Group*, Integers **26** (2026), A125.
[Journal PDF](https://math.colgate.edu/~integers/aa125/aa125.pdf)

## Motivation

The candidate family replaces a search over all $n!$ permutations by a
maximization over at most $\lfloor n/2\rfloor$ explicitly specified permutations.

## Gap

Pain’s equation (4) evaluates each candidate, and Table 1 illustrates the
family for small sizes. The unnumbered claim on p. 7 is “the global maximum
seems to be always achieved within this family.” The continuous
uniform-marginal extremizer concerns a different feasible set.
[Preregistration #35761](https://github.com/the-omega-institute/trureturing/issues/35761) ·
[Continuous analogue](https://doi.org/10.1080/10920277.2017.1282876)

## Route

The gain from swapping images $a,b$ in rows $i<j$ equals
$3(j-i)(b-a)(i+j-a-b)$. Its nonpositivity gives two pair inequalities for
maximizers. While removing the least remaining image, those inequalities
force endpoint removal and forbid a right removal immediately after a left
removal. The right removals form an initial block of size $s$, with
$3s\le n+1$ from the final right step. When $n\ge3$, the $s=1$ candidate has
positive score and excludes the identity. When $n=2$, the transposition
attains zero, the same score as the identity.

## Falsifier

A permutation scoring strictly above every admissible candidate would
refute attainment. A maximizer outside the stated family for $n\ge3$ would
refute the structural strengthening.

## Evidence

`D5/S3/Combinatorics/PermutationOptimization/PainCubicMaximum.result` gives
the singleton score, family attainment, and the necessary shape of every
maximizer for $n\ge3$. Its indices are zero-based, preserving signed differences.

## Triage

Tier 1 external conjectural claim. The endpoint argument gives the stronger
necessary parameter bound $3s\le n+1$ for all maximizers for $n\ge3$.
The exact optimal parameter and the odd-power generalization are outside
the checked theorem.

## ASSUMED-UNVERIFIED

Worldwide literature completeness and priority are unverified.
