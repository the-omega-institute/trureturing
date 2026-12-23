---
slug: benfield-lippard-2025-pisano-infinite-range
bibkey: benfieldlippard2025pisanozeros
doi: null
url: https://arxiv.org/abs/2407.20048v2
triage: theorem
motivation_gids:
  - D5/S3/Arith/Pisano/BenfieldLippardPisanoInfiniteRangeRefutation.result
---

# Infinite range of Pisano zero counts

## Problem

Brennan Benfield and Oliver Lippard, *Connecting Zeros in Pisano Periods to
Prime Factors of K-Fibonacci Numbers*, arXiv:2407.20048v2, §5,
Conjecture 5.3, give the range of $\omega_{(a,b)}(m)$ for $m>1$. Clause (vi)
reads “infinite in all other cases.” [Printed p. 15](https://arxiv.org/pdf/2407.20048v2#page=15)

For integers $a,b$, define $F_0=0$, $F_1=1$, and
$F_{n+2}=aF_{n+1}+bF_n$. A shift $P>0$ is an eventual period modulo $m$
if there is a natural start $s$ such that $F_{n+P}\equiv F_n\pmod m$ for
every $n\ge s$. The Pisano period is the least such $P$, and
$\omega_{(a,b)}(m)$ counts the zero residues for $s\le n<s+P$ at a valid
start $s$. Consecutive such blocks differ by cyclic rotation, so their
zero counts agree. A zero-free tail has count zero.
[Shortest period and order, p. 1](https://arxiv.org/pdf/2407.20048v2#page=1) ·
[Recurrence, p. 14](https://arxiv.org/pdf/2407.20048v2#page=14) ·
[Zero-free-tail convention, p. 15](https://arxiv.org/pdf/2407.20048v2#page=15)

For every fixed pair $(a,b)$ outside (i)–(v) and every natural bound $B$,
clause (vi) asserts that there is a modulus $m>1$ with
$\omega_{(a,b)}(m)>B$. Infinitude and unboundedness are equivalent for this
set of natural counts. The exclusions are the pairs
$\{(0,1),(1,0),(-1,-1),(-2,-1),(2,-1)\}$ from (i) and the pairs
$\{(-1,0),(1,-1),(0,-1)\}$ covered by (i) at $m=2$ and by (ii) at $m>2$.
The remaining exclusions are $b=1$ with $a\ne0$ in (iii), $b=-1$ with
$a\notin\{-2,-1,0,1,2\}$ in (iv), and $b\ne\pm1$ with $|a|-|b|=1$ in (v).
[Printed statement](https://arxiv.org/pdf/2407.20048v2#page=15)

## Motivation

The paper reports that the $(3,4)$ zero count stays in $\{0,1,2\}$ for
$m<20{,}000$. The clause (v) dossier likewise records a bounded
$(3,4)$ observation, with the range in its table taken over
$2\le m\le20{,}000$. That dossier's Lean result uses $(3,2)$ at $m=13$
to refute clause (v). The question for clause (vi) is whether the
observed bound at $(3,4)$ holds over every modulus $m>1$.
[Printed p. 15](https://arxiv.org/pdf/2407.20048v2#page=15) ·
[Clause (v) dossier](pisano-order-range-refutation.md)

## Gap

The literature screen in the preregistration covered the arXiv version
record and the citing work indexed by OpenAlex, *Fixed Points of
K-Fibonacci Sequences*. The latter gives period results at primes. The
screen found no uniform $(3,4)$ zero-count bound in those sources, and
the repository's clause (v) proof concerns a different assertion.
[Preregistration #41623](https://github.com/the-omega-institute/trureturing/issues/41623) ·
[arXiv record](https://arxiv.org/abs/2407.20048) ·
[OpenAlex](https://openalex.org/W4401202436) ·
[Citing work](https://arxiv.org/abs/2404.08194)

## Route

The pair $(3,4)$ is absent from both finite lists, has $b=4$, and gives
$|3|-|4|=-1$. It therefore lies outside all five printed cases. The
identity $5F_n=4^n-(-1)^n$ follows by induction in this recurrence.

For even $m$, each term at a positive index is odd. A periodic tail
cannot start at index zero because a positive shift would then have to
return to zero. Thus the zero count is zero.

For odd $m$, let $z$ be the multiplicative order of $-4$ modulo $5m$.
If $F_n\equiv0\pmod m$, the closed form gives
$4^n\equiv(-1)^n\pmod{5m}$, hence $z\mid n$. The shift $2z$ is a period
from index zero. Indeed both $4^{2z}$ and $(-1)^{2z}$ are congruent to
one modulo $5m$. The closed form then gives
$5m\mid 5(F_{n+2z}-F_n)$, which can be cancelled as integer
divisibility even when $5\mid m$. A least eventual period has length at
most $2z$. Every half-open interval of this length contains at most
two multiples of $z$, including intervals starting later in the tail.

## Falsifier

A modulus $m>1$ with three or more zeros in a valid block of its least
eventual period at $(3,4)$ would falsify the bound. Taking $B=2$ in the
printed clause would require precisely such a block.

## Evidence

`D5/S3/Arith/Pisano/BenfieldLippardPisanoInfiniteRangeRefutation.result` proves
`¬ claim`. Its proof establishes the uniform bound of two at $(3,4)$
for every $m>1$ and every valid start of the least eventual period,
including moduli where the sequence only becomes periodic after a
transient.

The following finite witnesses can be checked directly by iterating
the residue pair $(x,y)\mapsto(y,3y+4x)\pmod m$ from $(0,1)$. Each
displayed tail has the stated period because its initial pair first
returns at that length.

| $m$ | Tail start | Least period | One block of residues | Zero count |
| --- | --- | --- | --- | --- |
| 2 | 1 | 1 | $1$ | 0 |
| 3 | 0 | 2 | $0,1$ | 1 |
| 5 | 0 | 10 | $0,1,3,3,1,0,4,2,2,4$ | 2 |

These finite checks supply attainment of each value in $\{0,1,2\}$.
Together with the uniform upper bound they give the exact range by
direct calculation and proof. The Lean declaration certifies the
bound used in the refutation.

## Triage

Tier 1 theorem. The exact published assertion and the all-moduli
falsifier are identified in the preregistration. The open-problem
resolution concerns the printed clause (vi).
[Preregistration #41623](https://github.com/the-omega-institute/trureturing/issues/41623)

### What the settlement shows

- **Proved.** The printed split assigns $(3,4)$ to (vi) even though its
  characteristic polynomial has the root $-1$. The closed form and
  parity reduce the zero counts to a bound of two. The same bound
  rules out the instance $n=3$ of the adjacent Conjecture 5.4 for
  $(3,4)$ in the printed case (vi).
  [Conjectures 5.3 and 5.4, p. 15](https://arxiv.org/pdf/2407.20048v2#page=15)
- **Open here.** A candidate condition for the bounded family in (v)
  is $b\ne\pm1$ and $b\in\{1-a,1+a\}$. Evaluating
  $x^2-ax-b$ at $1$ and $-1$ gives exactly the two root conditions.
  This includes $(3,4)$ and excludes the clause (v) witness $(3,2)$.
  Taking the absolute value of the printed difference would still
  include $(3,2)$. The general bounded-range assertion for the root
  condition and the resulting infinite-range assertion for the
  remaining cases are open within this dossier.
  [Clause (v) dossier](pisano-order-range-refutation.md)

## ASSUMED-UNVERIFIED

Worldwide priority and a comparison with any journal version are
unverified. The corrected assertions above remain candidates.
