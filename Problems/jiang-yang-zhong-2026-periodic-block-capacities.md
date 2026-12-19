---
slug: jiang-yang-zhong-2026-periodic-block-capacities
bibkey: jiangyangzhong2026blockpolytopes
doi: 10.48550/arXiv.2607.22008
url: https://arxiv.org/abs/2607.22008v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Geometry/AlternatingAdjacentSumGorenstein.result
  - D5/S3/Combinatorics/Kozlov/TransferCount.card_chainG
---

# Adjacent block polytopes with periodic capacities

## Problem

Jiang, Yang and Zhong ask which transfer compression and Gorenstein results
extend to periodic capacity words or to capacities from a finite alphabet.
In their setting the real variables are nonnegative, the blocks have equal
size, and bounds apply to sums at adjacent blocks of a path or cycle.
[Problem 5, p. 17](https://arxiv.org/pdf/2607.22008v1#page=17)

## Retained inequalities and translation

For every path on at least two blocks or cycle on at least three blocks,
with a positive number $a$ of coordinates per block, retain terminal path
edges and retain any other edge exactly when its capacity is strictly less
than the sum of its two neighbors. All discarded bounds follow from the
retained inequalities. A retained edge has a positive real point tight
there with every other original edge inequality strict. The Lean declarations
`mem_polytope_iff_retained`, `edge_redundant_iff` and
`retained_iff_strict_edge_point` state these conclusions.

For positive rational capacities write $b_e=u_e/v_e$ in reduced terms.
For each positive integer $c$ and integral vector $z$,
`integerTranslation_iff` proves
[
\operatorname{int}((n+c)P)\cap\mathbb Z^{am}
=z+(nP\cap\mathbb Z^{am})\quad\text{for every integer }n\ge0
]
exactly when $z=\mathbf1$ and $cu_e=2av_e+1$ for every retained edge.
The codegree for positive real capacities is
$\lfloor 2a/\min_e b_e\rfloor+1$. With translation, the codegree is $c$,
and the interior lattice set at that scale is the singleton all-ones point.
For positive integral capacities, `integralCapacity_translation_iff`
characterizes existence of a shift by equality of all retained capacities
to one positive divisor of $2a+1$.

The strict witness supplies bounded rounding corrections attaining both
large-dilate maxima. The strict bound uses the ceiling minus one, even
when the scaled capacity is an integer. Coprimality permits the two
endpoint residues to occur above the rounding threshold. These are the
inequality and residue arguments specific to this family. General
primitive-support criteria appear in Bruns–Römer, Lemma 2, and
Hamano–Hibi–Ohsugi. The scalar alternating path case is formalized in
`AlternatingAdjacentSumGorenstein`.
[Bruns–Römer](https://arxiv.org/abs/math/0508392) ·
[Hamano–Hibi–Ohsugi](https://arxiv.org/abs/1603.09613) ·
[Jiang–Wen–Zhong](https://arxiv.org/abs/2607.14887v1)

## Remaining formal scope

The vertex and denominator classification requires reducing extreme points
to single-coordinate blocks and analyzing tight-edge components. The
exception to integrality after clearing retained denominators is a feasible
all-tight odd cycle whose scaled capacity sum is odd.

For enumeration at a fixed dilation, the outstanding bridge groups actual
lattice points by block heights, with stars-and-bars weights. The ordered
matrix product counts paths and its trace counts cycles. Repetition of a
period product gives the rational length series in each residue class.
The same-capacity transfer precedents include Bóna–Ju–Yoshida and
Engström–Kohl.
[Bóna–Ju–Yoshida](https://arxiv.org/abs/math/0606163) ·
[Engström–Kohl](https://arxiv.org/abs/1704.00652) ·
[Exact target](https://github.com/the-omega-institute/trureturing/issues/45743)
