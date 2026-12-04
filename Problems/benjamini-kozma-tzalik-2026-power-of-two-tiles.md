---
slug: benjamini-kozma-tzalik-2026-power-of-two-tiles
bibkey: benjaminikozmatzalik2026tiles
doi: 10.37236/14513
url: https://arxiv.org/abs/2303.07956v2
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/IntegerTilings/PowerOfTwoTile.result
---

# The size restriction for translational tiles among powers of two

## Problem

Itai Benjamini, Gady Kozma and Elad Tzalik, *The Number of Tiles of* ℤᵈ,
Electronic Journal of Combinatorics 33(3), #P3.28 (2026), page 6, Question 9,
ask whether the only tiles contained in the set of powers from $2^0$ through
$2^n$ are sets of size one and two. Page 1 defines a tile by a disjoint
union of translates of the tile. The question also asks for the number of
such tiles at each cutoff. [Journal](https://doi.org/10.37236/14513)

The resolved assertion is that for every natural $n$ and every finite subset
$S$ of those powers, if $S$ tiles the integers by translation, then
$|S|=1$ or $|S|=2$.

## Motivation

The question concerns sparse subsets of the integers with geometric
spacing. A three-element tile suffices to refute the proposed restriction.

## Gap

The affirmative size restriction was preregistered in
[#39587](https://github.com/the-omega-institute/trureturing/issues/39587)
before the directed probe. The literature check in that issue found no
settlement of the yes/no clause in the surveyed sources, including the
follow-up arXiv:2611.05321v1. Publication priority remains unverified.

## Route

At $n=4$, let $S=\{1,4,16\}$ and $T=\{0,1,2\}+9\mathbb Z$.
The sums modulo nine yield the disjoint triples $(1,2,3)$, $(4,5,6)$
and $(7,8,0)$. Every integer $x$ selects exactly one $s\in S$ by its
residue. Its translation is uniquely determined as $x-s\in T$.
The three exponents are $0,2,4$.

## Falsifier

The affirmative size clause fails because the exhibited tile has exactly
three elements, each in the permitted set at cutoff four.

## Evidence

`D5/S3/Combinatorics/IntegerTilings/PowerOfTwoTile.claim` is the closed
proposition for the universal size restriction. Its predicate
`Tiles` requires a unique tile point for every integer, with the translation
determined by subtraction. This condition entails nonemptiness.
`D5/S3/Combinatorics/IntegerTilings/PowerOfTwoTile.result` has type
`Not claim`. The private theorem `tile` establishes the periodic witness
on all integers. The result uses the axioms `propext`, `Classical.choice`
and `Quot.sound`. [Source note](../Library/Convexity/benjaminikozmatzalik2026tiles.md)

## Triage

Tier 1, refuted for the one-or-two size clause. The cyclic factorization
and its lift give the designated Lean refutation. The following
classification and sharp cutoff are proved symbolically, outside this
Lean verification.

**Possible sizes.** Across all cutoffs, the possible sizes are $2$ and
every positive odd integer. By Coven–Meyerowitz's Theorem B1, if a prime
$p$ divides $|S|$, then $\Phi_{p^a}$ divides $\sum_{s\in S}X^s$ for some
$a\ge 1$. Reduce the sum modulo $X^{p^a}-1$. The coefficient of $X^r$
then counts points in residue $r$ modulo $p^a$. The reduced polynomial is
still divisible by $\Phi_{p^a}=\sum_{j=0}^{p-1}X^{jp^{a-1}}$, and its
quotient has degree less than $p^{a-1}$. Thus the $p$ counts lying over
each residue modulo $p^{a-1}$ are equal.
[Coven–Meyerowitz, Theorem B1](https://arxiv.org/abs/math/9802122v1)

For even $|S|$, use $p=2$. A point $2^i$ with $i<a-1$ would have no
power of two in its paired residue $2^i+2^{a-1}$ modulo $2^a$. With
such points excluded, the only occupied residues are among $0$ and
$2^{a-1}$. The latter can contain only $2^{a-1}$ itself, so equality
of the counts forces exactly one point in each class. Size $2$ occurs
with $\{1,2\}$ and translations $2\mathbb Z$, and size $1$ occurs with
$\{1\}$ and translations $\mathbb Z$. For each odd $k>1$, take
$b=2^L\equiv1\pmod{k}$ with $L>0$, and set $d=b-1$. Because $k\mid d$,
the binomial expansion gives $b^j\equiv1+jd\pmod{kd}$. For
$0\le j<k$, the translates of $\{0,\ldots,d-1\}$ by these residues
partition the residues modulo $kd$. This makes $\{b^j:0\le j<k\}$ a
$k$-point tile with translation set $\{0,\ldots,d-1\}+kd\mathbb Z$.
[Preregistration follow-up](https://github.com/the-omega-institute/trureturing/issues/39587#issuecomment-7403420810)

**First cutoff.** The first cutoff admitting a tile of size greater than
two is $n=4$. At $n\le3$, a larger tile could only have size three,
since size four is excluded above. For size three, the equal-count
condition at $p=3$ puts all three points in one fiber modulo
$3^{a-1}$, one point in each of its three residues modulo $3^a$.
The case $a=1$ would require a point divisible by $3$. Thus $a\ge2$
and the three powers are congruent modulo $3$. Their exponents have
the same parity, while the indices $0$ through $3$ contain only two
indices of each parity. The witness in Route attains $n=4$.
[Preregistration follow-up](https://github.com/the-omega-institute/trureturing/issues/39587#issuecomment-7403420810)

Question 9's count at each cutoff is outside this Lean verification.


## ASSUMED-UNVERIFIED

The full count at each cutoff has no Lean verification in this module.
