---
slug: jiang-yang-zhong-2026-periodic-block-capacities
bibkey: jiangyangzhong2026blockpolytopes
doi: 10.48550/arXiv.2607.22008
url: https://arxiv.org/abs/2607.22008v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Geometry/AlternatingAdjacentSumGorenstein.result
  - D5/S3/Combinatorics/Kozlov/TransferCount.card_chainG
  - D5/S1/Recurrence/FiniteTransferSeries.walks_resolvent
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
The strict witness extends to a relatively open subset of its supporting
hyperplane. The retained-edge and coordinate faces have affine dimension
one less than the ambient dimension by `retained_face_finrank` and
`coordinate_face_finrank`.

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

## Height enumeration and periodic edge lengths

The actual integer dilation points are equivalent to a height tuple with
one bounded composition in each block. Every height is bounded by the
largest active floored capacity at that dilation. A height of s in a
block of size a contributes a stars-and-bars multiplicity of
binomial(s+a−1,a−1). The count is the sum over admissible height tuples of
the product of these multiplicities.

The matrix for each threshold admits exactly the pairs whose sum fits
that threshold and contributes the multiplicity of the destination
height. The ordered path product is paired with the initial weight row
and the all-ones terminal column. For labeled cycles the trace includes
the closing edge and weights each block exactly once. These are
`card_path_dilate` and `card_cycle_dilate`.

In a period of p edges with product M, an edge word of length kp+r
has product M to the power k followed by the first r transitions.
For each residue r, `periodic_residue_rational` proves that both
edge-length series admit det(I−y^p M) as a common denominator.
The constant term of this determinant is one. Path lengths start at
one edge and cycle lengths at three edges. The coefficient statements
and the finite transfer resolvent give the corresponding enumerations.
The same-capacity precedents include Bóna–Ju–Yoshida and Engström–Kohl.
[Bóna–Ju–Yoshida](https://arxiv.org/abs/math/0606163) ·
[Engström–Kohl](https://arxiv.org/abs/1704.00652)

## Remaining formal scope

The vertex and denominator classification requires reducing extreme points
to single-coordinate blocks and analyzing tight-edge components. The
exception to integrality after clearing retained denominators is a feasible
all-tight odd cycle whose scaled capacity sum is odd. The rational series
treat periodic words, and a separate argument is needed for the boundary of
arbitrary infinite prefixes over a finite alphabet.
[Exact target](https://github.com/the-omega-institute/trureturing/issues/45743)
