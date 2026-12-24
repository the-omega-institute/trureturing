---
slug: telveenus-2026-linear-complete-permutation-count
bibkey: telveenus2026permutationpolynomials
doi: 10.48550/arXiv.2608.09136
url: https://arxiv.org/abs/2608.09136v2
triage: theorem
motivation_gids:
  - D5/S3/Arith/FiniteFields/CalderiniOddSpectrum.result
---

# Telveenus's linear complete permutation polynomial count

## Problem

Conjecture 19 asks whether for each prime $p>3$ there is a constant
$c_p$ such that the number $N(p,e)$ of degree-one complete permutation
polynomials over $S_{\mathbb Z/p^e\mathbb Z}$ equals
$c_p p^{2e-2}$ for all integers $e\ge0$. The count includes all
$AX+B$ for which evaluation of both $AX+B$ and $(A+1)X+B$ is bijective.
[Conjecture 19, p. 6](https://arxiv.org/pdf/2608.09136v2#page=6)

## Motivation

The frozen theorem `CalderiniOddSpectrum.result` gives exact
multiplicities for the difference-fiber sizes of $x\mapsto x^{-1}+x^5$
over fields of order $2^m$ for odd $m\ge3$. It motivates tracking
fiber sizes as part of a finite polynomial count. Here the projection
from a complete affine polynomial to its slope has one fiber of
size $p^{2e}$ per admissible slope for $e\ge1$.

## Gap

Theorem 16 counts linear permutation polynomials with $B$ free.
Proposition 17 gives the additional unit condition on $A+1$ for
completeness. Remark 2 draws its proportionality constants from
Programme-2, which counts slopes. The full count in Conjecture 19
requires accounting for all $B$ at each modulus.
[Theorem 16 and Proposition 17, p. 5](https://arxiv.org/pdf/2608.09136v2#page=5)
[Remark 2, p. 6](https://arxiv.org/pdf/2608.09136v2#page=6)
[Programme-2, pp. 9–10](https://arxiv.org/pdf/2608.09136v2#page=9)

## Route

Use $R_e=(\mathbb Z/p^e\mathbb Z)[t]/(t^2+3)$, with $t=i+j+k$
in the paper's ring. The quaternion basis gives unique coordinates
$w+at$. The cross terms in $t^2$ cancel in pairs and the three
squares sum to $-3$, which gives the quotient multiplication.
For $A=w+at$, multiplication by $A$ has determinant $w^2+3a^2$.
Completeness tests this norm and
$(w+1)^2+3a^2$ for invertibility. Translation by $B$ preserves
bijectivity. Evaluation at $0$ gives $B$, and evaluation at $1$
then recovers $A$, so the polynomial and affine-map counts agree.

| $p$ | $e$ | Admissible slopes | Full count |
| --- | --- | ---: | ---: |
| 5 | 1 | 23 | 575 |
| 5 | 2 | 575 | 359,375 |

The full count at exponent one fixes the proportionality constant
at $575$. At exponent two the conjecture then predicts $14{,}375$.

For $p>3$ and $e\ge1$, both unit tests depend only on the slope
modulo $p$. Every admissible slope modulo $p$ has $p^{2e-2}$ lifts.
If $-3$ is a square modulo $p$, the reduction is
$\mathbb F_p\times\mathbb F_p$ and both coordinates must avoid
$0$ and $-1$, giving $(p-2)^2$ slopes at exponent one. If $-3$ is
a nonsquare, the reduction is $\mathbb F_{p^2}$ and only $0$ and
$-1$ are excluded, giving $p^2-2$ slopes. Write this exponent-one
count as $s_p$. The normalized count is $s_p p^{2e-2}$ and the
full count is $s_p p^{4e-2}$. Normalization fixes $B=0$, or
equivalently identifies maps that differ by an output constant.
Hu and Sha's general exceptional-unit count also yields the slope
count by taking the exceptional unit to be $-A$.
[Hu and Sha, Corollary 1.4](https://arxiv.org/pdf/1612.04539v4)

## Falsifier

A discrepancy in the coordinate multiplication, either unit test,
the admissible slope tallies, or the free constant factor would
invalidate this witness. A source convention identifying maps
modulo output translation would change the claim being tested.

## Evidence

The Lean owner states `claim : Prop` and `result : ¬ claim`.
The frozen `result` uses finite certificates at moduli 5 and 25. The
Blueprint records the typed `Refuted` resolution for this dossier.
The general positive-exponent formula above is a mathematical derivation.
[Issue #44271](https://github.com/the-omega-institute/trureturing/issues/44271)
[Frozen record](../Golden/Frozen/state/D5/S3/Algebra/FiniteRings/TelveenusAffineCountRefutation.lean.json)
[Blueprint](../Blueprint/D5/S3/Algebra/FiniteRings/TelveenusAffineCountRefutation.md)

## Triage

`theorem`. The counterexample uses $e=1,2$, so it also refutes
the full-count conjecture restricted to positive exponents.

## ASSUMED-UNVERIFIED

The bounded search recorded for #44271 found a general formula for the
normalized slope count and located no publication explicitly correcting
the printed full-polynomial count in Conjecture 19. Priority for that
explicit correction and coverage of corrections or follow-ups beyond the
searched versions and indexes remain unverified.
[Literature search](../Library/Algebra/telveenus2026permutationpolynomials.md#literature-search)
