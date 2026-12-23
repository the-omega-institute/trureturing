---
slug: eliahou-et-al-buchweitz-interval
bibkey: eliahou2023buchweitz
doi: 10.1007/s00574-022-00322-8
url: https://arxiv.org/abs/2011.09187v2
triage: theorem
motivation_gids:
  - D5/S3/Arith/Additive/NathansonProblem15
  - D5/S3/Arith/Additive/NumericalSemigroupRealizability
---

# The Buchweitz interval question

## Problem

Question 4.1 asks whether the Buchweitz set of every finite
$A\subseteq\mathbb Z$ is an integer interval, also when $A$ is restricted
to gapsets of numerical semigroups. Put

$$
\beta_A(n)=|nA|-(2n-1)(|A|-1),\qquad
\mathcal B(A)=\{n\ge2:\beta_A(n)>0\},
$$

where $nA$ is the set of sums of exactly $n$ elements, allowing
repetitions. The interval property requires all integers between any two
members of $\mathcal B(A)$ to belong to $\mathcal B(A)$.
[Question 4.1](https://arxiv.org/pdf/2011.09187v2#page=12)

## Motivation

The Buchweitz inequality detects an obstruction to a numerical semigroup
being Weierstrass. The interval question concerns the possible positions
of violations. The frozen motivation modules address prescribed intervals
in iterated sumsets and the realization of cofinite additive submonoids.
The proof below uses the gapset and exact iterated sums directly.
[Literature note](../Library/Semigroups/eliahou2023buchweitz.md)

## Gap

The interval families exhibited in §3 leave the general interval question.
The separate Question 4.3 asks for every finite $T\subseteq\{2,3,\ldots\}$,
including $\varnothing$, to find a finite $A\subseteq\mathbb N_0$ with
$\mathcal B(A)=T$. It also asks for such a realization by a gapset. The
example below realizes $T=\{2,6\}$, with membership determined at every
$n\ge2$.
[Questions 4.1 and 4.3](https://arxiv.org/pdf/2011.09187v2#page=12)

## Route

Take $G=[1,86]\cup\{102,104,106,162,163,172,173\}$ with inclusive integer
intervals. Its complement in $\mathbb N_0$ contains $0$ and all integers at
least $174$. Its least positive member is $87$, so the sum of any two
positive members is at least $174$. This gives closure under addition and
cofiniteness. The semigroup has multiplicity $87$, Frobenius number $173$,
conductor $174$, depth $2$ and genus $93$.

Start with $R_0=\{0\}$ and iterate

$$
R_{n+1}=\bigcup_{g\in G}(g+R_n).
$$

Every sum of $n+1$ terms splits into a term $g\in G$ and a sum of $n$ terms.
Conversely each element of the union concatenates such terms. Induction
gives $R_n=nG$. The following set recurrence computes the nine finite rows
and verifies the whole interval at $n=9$.

```python
gaps = set(range(1, 87)) | {102, 104, 106, 162, 163, 172, 173}
assert len(gaps) == 93
sums = {0}
counts = []
for n in range(1, 10):
    sums = {s + g for s in sums for g in gaps}
    counts.append(len(sums))
assert counts == [93, 279, 460, 643, 828, 1015, 1193, 1371, 1549]
assert sums == set(range(9, 1558))
```

For any $n\ge9$ with $R_n=[n,173n]$, the translates $1+R_n$ and
$173+R_n$ overlap or touch since $n+173\le173n+2$. Both shifts belong to
$G$. They cover $[n+1,173(n+1)]$, and every element of $R_{n+1}$ lies in
that interval because $G\subseteq[1,173]$. This proves the exact tail by
induction. The weaker estimate $|nG|\le172n+1$ alone already implies
$\beta_G(n)\le93-12n<0$ for every $n\ge8$.

| $n$ | $\lvert nG\rvert$ | $(2n-1)(\lvert G\rvert-1)$ | $\beta_G(n)$ |
| ---: | ---: | ---: | ---: |
| 1 | 93 | 92 | 1 |
| 2 | 279 | 276 | 3 |
| 3 | 460 | 460 | 0 |
| 4 | 643 | 644 | −1 |
| 5 | 828 | 828 | 0 |
| 6 | 1015 | 1012 | 3 |
| 7 | 1193 | 1196 | −3 |
| 8 | 1371 | 1380 | −9 |
| 9 | 1549 | 1564 | −15 |
| $n\ge10$ | $172n+1$ | $184n-92$ | $93-12n$ |

## Falsifier

The exact support is $\mathcal B(G)=\{2,6\}$. In particular $2<3<6$
with signed values $(3,0,3)$ violates the interval property in the
gapset specialization and therefore also for finite integer sets. The
same triple violates unimodality.
[Question 4.2](eliahou-et-al-buchweitz-unimodality.md)

## Evidence

The first registered event asked for such a triple with
$2\le r<s<t\le12$ for any $2\le m\le12$ and
$G_{m,J}=[1,m-1]\cup\{m+j:j\in J\}$, where $J\subseteq[1,m-1]$.
These are exactly the gapsets with the given multiplicity and depth at
most two. Every such semigroup contains $m$ and all integers at least
$2m$. Conversely, the complement of each $G_{m,J}$ contains $0$ and all
integers at least $2m$, and any two of its positive elements sum to at
least $2m$.

For every $m$, a binary mask of length $m-1$ enumerates all $J$ once.
Applying the recurrence through $n=12$ gives 4,094 gapsets and 45,034
values at $2\le n\le12$, covering 675,510 gapset-and-index triples. For
each gapset with nonempty positive indices,
compare the cardinality of those indices with their maximum minus their
minimum plus one. The only gapset with any positive index is $\{1\}$,
whose positive indices fill $[2,12]$. The registered event is false. The
multiplicity-$87$ witness lies outside the registered multiplicity range
and its proof uses only the displayed gapset.
[Registered event](https://github.com/the-omega-institute/trureturing/issues/36960#issuecomment-7296967594) ·
[Witness calculation](https://github.com/the-omega-institute/trureturing/issues/36960#issuecomment-7297256522)

## Triage

A single cofinite additive semigroup refutes both scopes of Question 4.1
with an exact signed-count certificate. The finite enumeration answers
the separately registered event in its stated range.

## ASSUMED-UNVERIFIED

The witness proves existence and leaves multiplicity minimality
unverified. Literature priority is unclaimed. The case $T=\{2,6\}$ is
the realization furnished here for Question 4.3.
