---
slug: gravgaard-lee-2026-conjecture-2-8
bibkey: gravgaardlee2026decomposition
doi: null
url: https://arxiv.org/html/2506.12513v2#S2.Thmtheorem8
triage: theorem
motivation_gids:
  - D5/S1/Depth/ContinuedFractions/GaussInverseStep.gauss_inverse_step_recovers_quotient
---

# Gravgaard and Lee's Conjecture 2.8 on mixed continued-fraction sums

## Problem

Let $B=\bigcup_{k\in\mathbb N}F_{\le k}$, where $F_{\le k}$ consists of
limits of finite nested-fraction truncations $[a_1,\ldots,a_n]$ of an
infinite sequence with every partial quotient in $\{1,\ldots,k\}$.
Conjecture 2.8 in §2.1 asks whether

$$
B+\bigl([0,1]\setminus B\bigr)\equiv\mathbb R\pmod 1.
$$

Here the plus sign denotes Minkowski addition. Congruence means equality
after adding $\mathbb Z$ to both sides. For every real $r$, the claim
requires $x\in B$, $y\in[0,1]\setminus B$, and $m\in\mathbb Z$ with
$x+y=r+m$. The second summand may be either endpoint, a rational in the
interval, or an irrational with unbounded digits.
[Conjecture 2.8](https://arxiv.org/html/2506.12513v2#S2.Thmtheorem8) ·
[Library note](../Library/Asymptotics/gravgaardlee2026decomposition.md)

## Motivation

The Gauss inverse step recovers the first partial quotient by taking the
floor of a reciprocal. Comparing Gauss tails on either side of $1/2$
shows how the digit bound changes under $x\mapsto 1-x$. This is the
pairing forced by a mixed sum with fractional part zero.

## Gap

The source's fixed-bound discussion before Conjecture 2.7 uses a diameter
obstruction for $F_{\le k}+F_{\ge k}$. The union and complement in
Conjecture 2.8 require an obstruction that works across all bounds and
includes the terminating continued fractions in the complement.

## Route

Take $T(x)=\operatorname{fract}(1/x)$. On $(0,1)$ the first stream digit
is $\lfloor1/x\rfloor$ and the stream of $T(x)$ is the tail. Dropping
the first digit keeps any bound, and restoring it takes the maximum of
the tail bound and the first digit.

For $0<x<1/2$, one has $T(1-x)=x/(1-x)\in(0,1)$ and
$T^2(1-x)=\operatorname{fract}(1/x-1)=T(x)$. Applying the same identity
to $1-x$ covers $x>1/2$. At $x=1/2$ the first Gauss step gives zero and
the regular continued fraction terminates. Thus $B$ is closed under
reflection $x\mapsto1-x$.

For $x\in B$ and $y\in[0,1]\setminus B$, one has $0<x+y<2$.
An integer sum would be one, forcing $y=1-x\in B$. The obstruction
excludes residue zero from the fractional-part image of the mixed sum.

## Falsifier

A pair $x\in B$, $y\in[0,1]\setminus B$ with $x+y=1$ would invalidate
the obstruction. Checking such a pair requires an infinite bounded
regular stream for $x$ and exclusion of $y$ from every bounded class.

## Evidence

The Lean `claim` uses integer translates of mixed sums formed from
`limitDigitUnion` and its complement in $[0,1]$. For each bound $k$,
the limit set is defined by truncations of an infinite sequence of
natural digits in $\{1,\ldots,k\}$. The truncations start at $c_0=0$
and satisfy

$$
c_{n+1}(a_1,\ldots,a_{n+1})=\frac{1}{a_1+c_n(a_2,\ldots,a_{n+1})}.
$$

The proof uses `mem_boundedDigitClass_iff_limit` to equate the limit
union with the stream digit union `B`. Each bounded stream class
requires an entry at every index of `(GenContFract.of x).s`, with
numerator one and a positive integer denominator at most the given
bound. Then `residueCoverage_iff_integer_translates` converts coverage
by integer translates into equivalent fractional-part coverage of the
stream-based mixed sumset. The obstruction is

$$
0\notin \{\operatorname{fract}(s): s\in B+([0,1]\setminus B)\}.
$$

The registered endpoint
`D5/S1/Depth/ContinuedFractions/GravgaardLeeZeroResidue.result`
has target type `¬ claim` and uses this obstruction at the real input
zero. [Scribe source](../Blueprint/D5/S1/Depth/ContinuedFractions/GravgaardLeeZeroResidue.scribe.cs)

## Triage

Tier 1, the named external conjecture. The admission basis is
`open-problem-resolution`. The exact instance is residue zero, with a
symbolic exclusion over every eligible pair of summands. The obstruction
leaves the coverage of nonzero residues undetermined.
[Issue #44198](https://github.com/the-omega-institute/trureturing/issues/44198)

## ASSUMED-UNVERIFIED

The source comparison covers the displayed conjecture, the definition
of congruence, and the regular continued fractions in arXiv v2. Literature
completeness, priority, and journal-version agreement remain unverified.
