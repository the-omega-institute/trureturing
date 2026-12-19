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

Jiang, Yang and Zhong ask in arXiv:2607.22008v1, §4, Problem 5, p. 17:

> Periodic capacities. Study systems of the form
> \(R_i + R_{i+1} \le b_i\), where \(b_i\) is periodic or comes from
> a finite alphabet. Which parts of the compression and Gorenstein
> theory survive?

Equations (1)–(4) use nonnegative real coordinates in equal blocks of
size a ≥ 1. The adjacent-sum families have m ≥ 2 blocks for paths and
m ≥ 3 for labeled cycles. For paths only the m−1 actual edges take bounds.
The one-block convention in Remark 1.7 is a separate simplex.
[Versioned question](https://arxiv.org/html/2607.22008v1#S4.I1.i5)

## Motivation

The source derives height compression, length rationality and Ehrhart
properties for unit capacity. The existing alternating-capacity theorem
covers a scalar path family. The general height transfer and the lattice
classification need to account for every edge capacity and for cyclic closure.

## Gap

Problem 5 asks for a description of the surviving results. The partial structural
answer below treats arbitrary finite words of positive capacities, with
rationality assumed for the vertex denominator and translation
classifications. In the length direction it distinguishes a periodic word,
an aggregate over independent letters, and a single infinite word.

## Route

### Retained inequalities and translation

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

At n=0 the translation makes the interior lattice set at c a singleton.
Existence of an interior lattice point at that scale implies that the
all-ones point is interior, so uniqueness forces the center.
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

### Height enumeration and periodic edge lengths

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
The constant term of this determinant is one and cancellation may occur.
Path lengths start at one edge and cycle lengths at three edges. The cyclic
series closes the fixed-phase prefix of kp+r edges. Residue zero closes
whole periods. At nonzero residue the terminal prefix factor remains, and
the cyclic labeling need not be invariant under rotation by p. The direct
word-series rationality and coefficient statements give the corresponding
enumerations at fixed nonnegative integer dilation and common height bound.
The same-capacity precedents include Bóna–Ju–Yoshida and Engström–Kohl.
[Bóna–Ju–Yoshida](https://arxiv.org/abs/math/0606163) ·
[Engström–Kohl](https://arxiv.org/abs/1704.00652)

### Vertices, denominators, and the lattice case

Every extreme point has at most one positive coordinate in each block.
The extreme points are exactly the single-coordinate lifts of the extreme
height vectors. The allowed directions preserve zero heights and tight
retained edge sums. An alternating signing of a positive tight component
produces a two-sided perturbation, so with integral retained bounds a
nonintegral height at a vertex forces the entire odd cycle to be tight.
A feasible solution of those tight equations is itself a height vertex.
Its doubled heights are integral and have the parity of the sum of the
bounds. These results are formalized in `VertexHeights` and `TightHeights`.

Let $D_0$ be the least common multiple of the reduced denominators of the
retained capacities. The retained edge sums attain their bounds at vertices,
so every lattice dilation scale is a multiple of $D_0$. The exact denominator
is $2D_0$ when every cyclic edge is retained, the cycle is odd, the all-tight
heights at scale $D_0$ are feasible, and the sum of the scaled capacities is
odd. In all other cases the denominator is $D_0$. The equivalence
`latticeAt_iff_convexHull` relates integral extreme points to the convex
hull of a finite set of lattice points.

By `latticeGorenstein_iff`, ordinary lattice Gorensteinness holds precisely
when the retained capacities equal a positive integer divisor $B$ of
$2a+1$ and the retained graph is free of a full odd cycle. On a full odd
cycle the constant height $B/2$ is feasible and nonintegral. Both criteria
allow arbitrary positive rational capacities on discarded edges.
[Exact target](https://github.com/the-omega-institute/trureturing/issues/45743)

### Finite alphabets and arbitrary infinite prefixes

Summing over all words in a finite alphabet replaces the transfer product
by the corresponding power of the sum of the letter matrices. The aggregate
path and labeled cycle series admit the determinant of I−yA as a common
visible denominator, where A is the sum of the letter matrices. Its
constant term is one and cancellation may occur. The general rational
representation of actual word sums in `AlphabetTransfer.alphabet_wordSeries_rational`
gives these applications via the respective row-column observations and
short-length cutoffs. The path and trace coefficient theorems give the
aggregate counts.

For a single arbitrary infinite word, even the binary alphabet with
capacities 1 and 2 permits nonrational path-prefix length series.
At block size one and dilation one, two words first differing at their
terminal edge have different counts at that prefix length. The larger
capacity admits the additional assignment with terminal height 2 and
all preceding heights zero. The resulting map from infinite binary words
to actual prefix-count series is injective. Rational series over the
rationals are countable, so `PrefixNonrational` proves the existence of
an infinite word with a nonrational prefix series.


## Falsifier

A positive retained-edge witness must keep every other active bound
strict. Deleting a bound at equality with its neighboring sum must preserve
the region. At positive integer dilation an odd cycle can introduce a
factor two only if its all-tight solution is feasible and has odd scaled
capacity sum. For height transfer, the cyclic coefficient must include
the closing edge and exactly one weight for each labeled block.

## Evidence

The vertex denominator Scribe summarizes the partial settlement and links
the substantive Lean results for positive active capacities. [Planning issue](https://github.com/the-omega-institute/trureturing/issues/45743)

## Triage

The compiled theorems give a partial structural and length-counting answer
to the published question.
The geometry and per-dilate counts apply to every finite word of positive
real capacities. The arithmetic translation and lattice-vertex results
use positive rational capacities. At fixed dilation, each period is
nonempty and uses one common bound on the floored thresholds. Finite
alphabet aggregates use labeled letters, so different letters with the
same floored threshold retain their multiplicities.

The count-level compression and common visible denominators are established.
The full-state matrix intertwining in Lemma 2.1, the special
characteristic-polynomial and coefficient recursions and paper-specific
numerator identities in Theorems 1.2–1.4, the uniform cyclic logarithmic
derivative, and the general Ehrhart reciprocity and lattice h-star
consequences in Theorems 1.5–1.6 remain open in this settlement. The
common-capacity stable-set-polytope identification requires its own
hypotheses (for example, with a=1 a single edge of capacity 3 gives
3Δ₂). Nonpositive active capacities and the one-block simplex are outside
the classifications.

The codegree and translation clauses concern integer dilations. The
ordinary lattice Gorenstein clause uses integral vertices and that
translation criterion. Rational-dilate gradings, exact Ehrhart
quasiperiods, and general rational h-star numerator symmetry, unimodality
and gamma-nonnegativity remain separate topics.

## ASSUMED-UNVERIFIED

The finite-word classification was screened against the prior work
listed in the planning issue. Literature priority beyond that bounded
screen remains unverified.
