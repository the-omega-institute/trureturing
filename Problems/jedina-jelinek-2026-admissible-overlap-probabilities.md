---
slug: jedina-jelinek-2026-admissible-overlap-probabilities
bibkey: jedinajelinek2026avoiding
doi: 10.48550/arXiv.2612.14788
url: https://arxiv.org/html/2612.14788v1#S5.p2.1
triage: theorem
motivation_gids:
  - D5/S3/ConceptDynamics/PatternAvoidance/ArcherBourneDecomposition.card_avoids_312_321_cube_2143_eq_compositions
---

# Jediná and Jelínek’s admissible-overlap probabilities

## Problem

Section 5 of *Avoiding All Patterns Except One* asks the following.
[Question](https://arxiv.org/html/2612.14788v1#S5.p2.1) · [Source note](../Library/PermutationPatterns/jedinajelinek2026avoiding.md)

> For instance, what is the probability that a random permutation
> $A\in S_k$ satisfies $AO(A)=\{0,1,k\}$, and what can we say about its
> limit as $k$ tends to infinity? More generally, for a finite set $X$
> of non-negative integers containing both $0$ and $1$, what can we say
> about the limiting probability that a uniformly random $A\in S_k$
> satisfies $AO(A)=X\cup\{k\}$?

A size $0\le j\le k$ belongs to $AO(A)$ when the prefix of length $j$
and the subsequence of the $j$ smallest entries, read in position order,
induce the same permutation.
[Definition](https://arxiv.org/html/2612.14788v1#S1.SSx1.p2.1)

## Motivation

The frozen Archer–Bourne enumeration uses a bijection with constrained
compositions to count a permutation pattern class. Here the counting
bijection describes completions of a prescribed common pattern on the
two restrictions that define an overlap.
[Frozen counting theorem](../D5/S3/ConceptDynamics/PatternAvoidance/ArcherBourneDecomposition.lean#L923)

## Gap

Fix a finite $X\subseteq\mathbb N$ containing $0$ and $1$. Let $\ell=\max X$
and let $a_n$ count the permutations in $S_n$ with $AO(A)=X\cup\{n\}$.
The probability is $a_n/n!$, with $a_n=0$ for $n<\ell$ because overlaps
have size at most $n$. The finite recurrence applies for $n\ge\ell$,
and the limit is taken with $X$ fixed as $n\to\infty$. Taking $X=\{0,1\}$
gives the finite-size and limiting probabilities in the first question.
[#43052](https://github.com/the-omega-institute/trureturing/issues/43052)

## Route

Fix a common size-$j$ pattern $\rho$ and let $m$ count the entries shared
by the prefix and the smallest-values subsequence. The shared entries
are the $m$ smallest within the prefix and the first $m$ within the
smallest-values subsequence. Their induced patterns agree exactly when
$m\in AO(\rho)$. For a compatible $m$, put $d=j-m$. Choose the $d$
larger values in the prefix and the $d$ positions after the prefix for
the remaining small values. The two patterns determine the placements
on the union, and an arbitrary bijection matches the unused positions
and values. The number of completions is
$W_{n,j}(m)=\binom{n-j}{d}^2(n-j-d)!$ for $d\le n-j$, and zero otherwise.

When $j$ is an overlap, nesting the restrictions gives
$AO(A)\cap\{0,\ldots,j\}=AO(\rho)$. For $\ell\le j\le n$, write
$B_{n,j}=\sum_{m\in X\cup\{j\}}W_{n,j}(m)$. There are
$a_\ell B_{n,\ell}$ permutations with exactly $X$ among their overlaps
through $\ell$. If $n>\ell$, each such permutation has a first overlap
$j>\ell$, since $n$ is always an overlap. Its common pattern has overlap
set $X\cup\{j\}$, so the number with first later overlap $j$ is
$a_j B_{n,j}$. The weight $B_{n,n}$ is one. Thus, for every $n\ge\ell$,
$$
a_n+\sum_{\ell<j<n}a_j B_{n,j}=a_\ell B_{n,\ell}.
$$
At $n=\ell$ the sum is empty, $B_{\ell,\ell}=1$, and $a_\ell$ counts
permutations in $S_\ell$ with overlap set $X$.

For $\ell\le j\le n$, the positions of the $j$ smallest values form a
uniform $j$-subset. The size of its intersection with the prefix has
mass $q_{n,j}(m)=\binom jm\binom{n-j}{j-m}/\binom nj$ for $0\le m\le j$.
The identity $W_{n,j}(m)/n!=m!\,q_{n,j}(m)/(j!)^2$ normalizes each
multiplicity. For fixed $j$, the first moment $j^2/n$ forces the mass to
concentrate at $m=0$. Since $0\in X$, the contribution from $m\in X$ to
$a_j B_{n,j}/n!$ tends to $a_j/(j!)^2$. The summable bound $\ell!/j!$
follows from $m!\le\ell!$ on $X$, $a_j\le j!$, and total mass one.
At $j=\ell$ the weight sums over $X$ because $\ell\in X$. Each summand
for $\ell<j<n$ has an additional $m=j$ term, whose normalized
contribution is $a_j(n-j)!/n!\le 1/\binom nj$. Since $\ell\ge1$, their sum
is at most $3/n$ for $n\ge1$. For $n\ge3$ the $j=n-1$ reciprocal is $1/n$,
and each reciprocal for $2\le j\le n-2$ is at most $1/\binom n2$.
For $n=1,2$ the sum is empty. Taking the limit gives
$$
\lim_{n\to\infty}\frac{a_n}{n!}
=\frac{a_\ell}{(\ell!)^2}-\sum_{j>\ell}\frac{a_j}{(j!)^2}.
$$

## Falsifier

An enumeration of the exact overlap sets that violates the finite
recurrence would falsify its counting identity. For the limiting
argument, a violation of the summable bound or the bound on the
$m=j$ contributions on the stated ranges would invalidate that step.

## Evidence

The canonical public theorem
`D5/S3/Combinatorics/Permutation/JedinaJelinekAdmissibleOverlaps.result`
proves both the recurrence and the real limit. Its carrier
`Equiv.Perm (Fin n)` uses zero-based positions and ranks, which preserve
the paper’s relative orders. The scoped Lean report for the canonical
module records the theorem’s axiom closure as `propext`,
`Classical.choice`, and `Quot.sound`.
[Lean result](../D5/S3/Combinatorics/Permutation/JedinaJelinekAdmissibleOverlaps.lean#L1698) · [Scribe source](../Blueprint/D5/S3/Combinatorics/Permutation/JedinaJelinekAdmissibleOverlaps.scribe.cs)

For $X=\{0,1\}$, direct enumeration and the recurrence agree for $n=1$
through $9$, giving $1,2,2,8,40,248,1792,14744,135784$. Truncating the
series at $J\ge\ell$ gives a value at most $1/(J\,J!)$ above the limit,
using $a_j/(j!)^2\le1/j!$ and the geometric bound on the factorial tail.
The exact rational truncation at $J=22$ and this bound give a limit of
$0.42721861992027026$ rounded to 17 decimal places. The enumeration,
truncation bound, and decimal are supplementary calculations.

## Triage

Theorem. The scoped Lean result covers the stated recurrence and limit.
The canonical module awaits repository freeze.

## ASSUMED-UNVERIFIED

Literature coverage beyond arXiv v1 and the related results it cites is
incomplete.
