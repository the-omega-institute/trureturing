---
slug: agama-2018-power-sets
bibkey: agama2020completesets
doi: 10.1007/s13226-020-0433-5
url: https://arxiv.org/abs/1802.05124v2
triage: theorem
motivation_gids:
  - D5/S3/Arith/Congruence/FiroozbakhtLeastSelfDivisorPowerMinusOne.firoozbakht_a092028
---

# Complete power sets over the integers

## Problem

Theophilus Agama's *Complete Sets*, Definition 3.1 on printed p. 818,
calls a finite set of integers $A$ complete if $P(A)=bS(A)$ for some
integer $b$, where $P(A)$ and $S(A)$ are the product and sum of its
distinct elements. A set with sum zero is complete exactly when its
product is zero. [Journal, p. 818](https://insa.nic.in/writereaddata/UpLoadedFiles/IJPAM/Vol51_2020_3_ART04.pdf#page=2)

This dossier anchors Question 1 of both arXiv editions, which asks whether
a complete power set of the form $\{r,r^2,\ldots,r^n\}$ exists. The
journal treats power sets over the natural numbers in Theorem 3.9.
[arXiv v1](https://arxiv.org/pdf/1802.05124v1#page=6) · [arXiv v2](https://arxiv.org/pdf/1802.05124v2#page=6) · [Journal, Theorem 3.9, p. 822](https://insa.nic.in/writereaddata/UpLoadedFiles/IJPAM/Vol51_2020_3_ART04.pdf#page=6) · [Library reference](../Library/Asymptotics/agama2020completesets.md)

## Motivation

The existence question admits a classification over all integer bases.
The frozen Firoozbakht result gives a related use of congruences and
coprimality to control divisors of powers in a different arithmetic
problem. [Firoozbakht divisor theorem](../D5/S3/Arith/Congruence/FiroozbakhtLeastSelfDivisorPowerMinusOne.lean)

## Gap

Theorem 3.9 states the exclusion for positive bases $r\ge2$ and $n>1$.
Its printed proof drops the factor $r^n$ from the product while dividing
the sum by $r$. From $r^E=b\,rG_n$, where $E=n(n+1)/2$ and
$G_n=1+r+\cdots+r^{n-1}$, cancellation gives $r^{E-1}=bG_n$. The printed
equation has $r^{E-n}$ on the left. The coprimality argument below
establishes the positive-base exclusion. At $r=1$, the printed proof
sums $n$ indexed copies of $1$. The finite set $\{1\}$ has sum and
product both equal to $1$, so it is complete for every $n\ge1$.
[Journal, Theorem 3.9, p. 822](https://insa.nic.in/writereaddata/UpLoadedFiles/IJPAM/Vol51_2020_3_ART04.pdf#page=6)

The Nagell–Ljunggren equation concerns when the geometric quotient is a
perfect power for positive bases. Here the issue is when it is a unit
for signed bases. [Bugeaud and Mihăilescu, §1](https://journals.msp.org/mscand/article/download/659/658)

## Route

For every integer $r$ and integer $n\ge 1$, the set
$`A(r,n)=\{r^i : 1\le i\le n\}`$ is complete exactly when

$$
n=1,\qquad r=0,\qquad r=1,\qquad \text{or}\qquad (r,n)=(-2,2).
$$

Every singleton is complete with multiplier $1$. For $n\ge1$, the bases
$0$ and $1$ give the singletons $`\{0\}`$ and $`\{1\}`$. The base $-1$ gives
$`\{-1,1\}`$ when $n\ge2$, with sum zero and product $-1$. The set for $n=0$
is empty, with sum zero and product $1$, so it is incomplete. The same
holds for $n<0$ if the indexing convention is extended to those integers.

For $t=|r|\ge2$, the magnitudes $t^i$ strictly increase, so all powers in
the set are distinct. Put $E=n(n+1)/2$ and $G_n=1+r+\cdots+r^{n-1}$.
Then $S(A)=rG_n$ and $P(A)=r^E$. Cancelling the nonzero $r$ from
$r^E=b rG_n$ shows that completeness is equivalent to $G_n\mid r^{E-1}$.
Since $G_n\equiv 1\pmod r$, it is coprime to $r$. A divisor of a power of
$r$ that is coprime to $r$ is a unit, so completeness is equivalent to
$`G_n\in\{1,-1\}`$. [Euclid, *Elements*, VII.30](https://mathcs.clarku.edu/~djoyce/java/elements/bookVII/propVII30.html)

For $n=1$, $G_n=1$. For $n=2$, the only unit value of $1+r$ with
$|r|\ge2$ occurs at $r=-2$. In fact the set $`\{-2,4\}`$ has sum $2$ and
product $-8$, so the multiplier is $-4$. For $n\ge3$, the identity
$(r-1)G_n=r^n-1$ would force $r^n=r$ if $G_n=1$ and $r^n=2-r$ if
$G_n=-1$. In both cases the right-hand side has magnitude at most $t+2$,
while $|r^n|\ge t^3\ge 4t>t+2$. Thus $`\{-2,4\}`$ is the only
non-singleton complete power set.

## Falsifier

A complete power set outside the classification, or an incomplete set
among the listed cases, would disprove the classification.

## Evidence

A scoped scratch proof on actual finite integer sets passed in Lean 4.35.0
with Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The source review
replayed the power-set proof and observed `propext`, `Classical.choice`
and `Quot.sound` in its axiom closure. The paired registrations in #37655
produce `DUPLICATE_BLOCK` for `prereg` in the research readout.
[Original written proof](https://github.com/the-omega-institute/trureturing/blob/12ede1e14c441cac92c96f399f073f71e073777d/src/number-theory/agama-complete-sets.md) ·
[Question 1 registration](https://github.com/the-omega-institute/trureturing/issues/37655#issuecomment-7313580082) ·
[Question 1 proof](https://github.com/the-omega-institute/trureturing/issues/37655#issuecomment-7314254780) ·
[Question 1 settlement](https://github.com/the-omega-institute/trureturing/issues/37655#issuecomment-7314256120)

## Triage

The signed-base classification is proved and kernel-checked in scratch
Lean. The set $`\{-2,4\}`$ witnesses existence with two distinct elements.

## ASSUMED-UNVERIFIED

Historical priority for the full signed-base classification remains unverified.
