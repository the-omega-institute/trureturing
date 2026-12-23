---
slug: wei-wei-2026-block-sign-field-generation
bibkey: weiwei2026oddzeta
doi: null
url: https://arxiv.org/abs/2612.03542v1
triage: theorem
motivation_gids:
  - D5/S3/Arith/InterlaceFan/Cyclotomic.zeta
---

# Wei–Wei's block-sign field generation

## Problem

Jesse D. Wei and Guo Wei pose the following in §6(1), p. 19.

> (1) Degrees of block-sign values. Prove that $S_n(M)/\pi^{2n+1}$ generates the field $F_M$ of Theorem 3.17 for every $M$ (Proposition 3.20).

For every natural $M\ge1$ and $n\ge1$, Definition 3.14 and Theorem 3.17 specify
$$
S_n(M)=\sum_{j\ge1,\ j\text{ odd}}
  \frac{\operatorname{sgn}(\sin(\pi j/(2M)))}{j^{2n+1}},
\qquad
F_M=\mathbb Q(\zeta_{d(M)})^+,
\qquad
d(M)=
\begin{cases}4M & M\text{ even},\\ M & M\text{ odd}.\end{cases}
$$
Here $\zeta_d=\exp(2\pi i/d)$ and the superscript $+$ takes the real
elements. The assertion is $\mathbb Q(S_n(M)/\pi^{2n+1})=F_M$.
[ArXiv v1](https://arxiv.org/pdf/2612.03542v1#page=19)

## Motivation

Theorem 3.17 proves inclusion in $F_M$. The generation question asks when
that inclusion is equality. The canonical primitive root in
`D5.S3.Arith.InterlaceFan.Cyclotomic.zeta` has exactly the source's
complex exponential convention.

## Gap

The secant formula gives an element of the real field. Equality of two
conjugate sums cannot be inferred from a comparison of individual secants.
Theorem 5.8 handles $M=2p$ with $p$ an odd prime. Proposition 3.20 gives the
bounded numerical degree test.

## Route

Group the series by all odd residues $a$ modulo $4M$. Pair opposite
residues to obtain half the signed sum of the bilateral weights
$W(a)=\sum_{j\in\mathbb Z}(a+4Mj)^{-2n-1}$. Splitting each bilateral weight
into the difference of two positive progression sums proves that $W$
strictly decreases with the canonical representative of $a$. Cotangent
partial fractions and the rational cotangent derivative polynomial express
the normalized weights algebraically.

For a cyclotomic automorphism with exponent $u$, the fourth root changes
by the character $\chi_4(u)$, so the effective residue multiplier is
$\chi_4(u)u$. Strict rearrangement characterizes equality of signed sums
by preservation of the lower half of the odd residues. The only unit
multipliers with this property have representatives $1$ and $2M-1$.
This condition is equivalent to fixing $z+z^{-1}$, where $z=\zeta_{4M}$ for
even $M$ and $z=\zeta_{4M}^4$ for odd $M$. Galois correspondence identifies
the generated field, and complex conjugation identifies its real elements.

## Falsifier

One pair $M,n\ge1$ and one automorphism of $F_M$ fixing the normalized
literal value while moving a field element would refute generation.
The stabilizer equivalence rules out such an automorphism for every pair.

## Evidence

| Source clause | Lean counterpart |
| --- | --- |
| All positive $M$ and $n$ | Universal natural arguments with `0 < M` and `0 < n` in `WeiWeiBlockSign.result`. |
| Sum over positive odd integers | `WeiWeiBlockSignProgression.paperSeries` sums over the subtype of odd naturals, whose members are positive. |
| Sine sign and denominator | The summand uses `Real.sign (Real.sin (Real.pi * j / (2 * M)))` over `j ^ (2 * n + 1)`. |
| Rational field of the normalized value | The left side of `result` takes membership in the intermediate field adjoined by the complex cast of the real series divided by the exact power of π. |
| Maximal real field and both conductors | The right side requires membership in the specified cyclotomic field and zero imaginary part. Equivalence for every complex element gives field equality. |

## Triage

Prospective Tier 1 at [#40605](https://github.com/the-omega-institute/trureturing/issues/40605).
The theorem proves generation uniformly and includes $M=1$ and $M=3$.
The strict comparison explains generation without a linear-independence
assumption on the secant weights. The finite numerical regime of
Proposition 3.20 and the generation assertion in Theorem 5.8 lie within
its scope.

## ASSUMED-UNVERIFIED

The literature screen is bounded by the indexed sources and versions
listed in the source note. It establishes no claim about global priority.

The four-slot escape registrations remain unfinished. [Exact audit gaps](https://github.com/the-omega-institute/trureturing/issues/40605#issuecomment-7450382527)
