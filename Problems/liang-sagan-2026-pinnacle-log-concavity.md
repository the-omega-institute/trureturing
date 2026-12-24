---
slug: liang-sagan-2026-pinnacle-log-concavity
bibkey: liang2026distributivelattices
doi: 10.1007/s11083-026-09735-2
triage: theorem
motivation_gids:
  - D5/S0/Certificates/Combinatorics/LiangSaganPinnacle/Result.pinnacleWord
url: https://arxiv.org/abs/2408.02782v2
---

# Log-concavity of ordered pinnacle class sizes

## Problem

J. Liang and B. E. Sagan, *Log-concavity and log-convexity via distributive
lattices*, Order 43 (2026), Article 21. In arXiv:2408.02782v2, §8 defines
the classes on printed p. 34 and introduces Question 8.6 there. Part (b)
appears on printed p. 35. [Source note](../Library/PermutationPatterns/liang2026distributivelattices.md)
[arXiv v2, p. 35](https://arxiv.org/pdf/2408.02782v2#page=35)

> Question 8.6. For all $n$ and $\sigma$:
>
> (a) Is the restriction of the middle order to $\mathrm{Pin}_n(\sigma)$ a distributive lattice?
>
> (b) Is the sequence $(\mathrm{pin}_n(\sigma))$ log-concave?

Let $[n]=\{1,\ldots,n\}$ and let $S_n$ be its permutations, with $S_0$
containing the empty permutation. A pinnacle of $\pi\in S_n$ is a
value $\pi_j$ at an internal position $1<j<n$ with
$\pi_{j-1}<\pi_j>\pi_{j+1}$. For a fixed word $\sigma$ of distinct
positive integers, $\mathrm{Pin}_n(\sigma)$ consists of the permutations
whose pinnacles, read from left to right, form exactly $\sigma$. Put
$a_n=\mathrm{pin}_n(\sigma)=|\mathrm{Pin}_n(\sigma)|$.

Section 1, printed p. 1, starts sequences at $a_0$ and defines
log-concavity by $a_{m-1}a_{m+1}\le a_m^2$ for every $m\ge1$ in
equation (1). Theorem 6.11, printed p. 24, includes size zero in the
permutation count sequence $(\#\mathrm{Av}_n(213))_{n\ge0}=(C_n)_{n\ge0}$.
Question 8.6(b) leaves the starting index and the inclusion of the empty
word implicit.
[§1](https://arxiv.org/pdf/2408.02782v2#page=1)
[Theorem 6.11](https://arxiv.org/pdf/2408.02782v2#page=24)

## Motivation

The frozen part-(a) module supplies the ordered pinnacle word
`pinnacleWord`. It reads `Equiv.Perm (Fin n)` in increasing position
order and retains exactly the values at internal strict maxima. The
counting fibre compares those values after translating each `Fin n`
value $v$ to the paper's label $v+1$. A fixed word in paper labels thus
defines a class even at sizes where some of its values are out of range.
[Lean definition](../D5/S0/Certificates/Combinatorics/LiangSaganPinnacle/Result.lean)

## Gap

- **Sizes starting at zero.** The universal assertion with the empty
  word included is false. Every nonempty word satisfies equation (1)
  for all $m\ge1$.
- **Sizes starting at one.** Every word, including the empty word,
  satisfies the adjacent inequality for all $m\ge2$.

## Route

If $n\ge1$ and $n+1\notin\sigma$, the maximum $n+1$ of any permutation in
$\mathrm{Pin}_{n+1}(\sigma)$ must be first or last, since it would be a
pinnacle at any internal position. Inserting $n+1$ at either end of a
permutation in $\mathrm{Pin}_n(\sigma)$ preserves its ordered pinnacle
word. The new maximum is an endpoint. The former endpoint next to it
cannot be a new pinnacle because it has a larger neighbour, and all old
internal neighbour comparisons are preserved. Deletion of the maximum
recovers the smaller permutation and the insertion end. The two ends
are distinct for $n\ge1$, so

$$a_{n+1}=2a_n\qquad(n\ge1,\ n+1\notin\sigma).$$

For a triple starting at $n\ge1$, if either $n+1$ or $n+2$ belongs to
$\sigma$, then $a_n=0$ because that label is out of range. Otherwise
doubling applies twice and gives $a_na_{n+2}=a_{n+1}^2$. For the triple
starting at $n=0$, a nonempty $\sigma$ gives $a_0=0$, so the inequality
also holds there.

## Falsifier

For $\sigma=\varnothing$, every permutation at sizes $0,1,2$ has no
internal position. The counts are $0!=1$, $1!=1$ and $2!=2$.
At centre $m=1$, equation (1) would require $1\cdot2\le1^2$. Inserting
the first value into the empty permutation has a single possible
position, so the doubling step begins at $n=1$.

## Evidence

The checked Lean statements give the three empty-word counts and the
failure of the zero-index inequality at $m=1$. They also give the
endpoint doubling identity, the inequality for every triple starting
at a positive size, and the inequality for every triple starting at
any natural size when $\sigma$ is nonempty. The recorded axiom closure
for each of the doubling identity and the two general inequalities is
`propext`, `Classical.choice` and `Quot.sound`.

## Triage

The counting theorem on positive sizes and the nonempty-word theorem
on sizes starting at zero both allow unattainable words. The Lean
statements range over lists of natural labels. A zero label, a repeated
label or a label larger than $n$ forces the class at size $n$ to be
empty. The middle-order question in part (a) has its own dossier.
[Question 8.6(a)](liang-sagan-2026-pinnacle-middle-order.md)

## ASSUMED-UNVERIFIED

The quotation and printed page locators refer to arXiv v2. The DOI
identifies the Order article. The intended starting index and the
inclusion of the empty word in Question 8.6(b) are unverified, as are
journal-version pagination and priority.
