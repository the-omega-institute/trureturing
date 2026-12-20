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
`WordTransfer.card_path_dilate` and `WordTransfer.card_cycle_dilate`.

Fix the positive block size $a$, the nonnegative integer dilation $q$ and
one bound $H$ for all floored thresholds at $q$. Use states $0,\ldots,H$ and
cast the transition matrices and observations to $\mathbb Q$.
For a matrix $B$ on these states, `FiniteTransferSeries.walks_resolvent`
gives a polynomial identity for the series with coefficient $u B^k v$
at degree $k+1$ and zero constant term. Both sides have a factor $x$,
so cancellation gives an unshifted series with denominator $\det(I-xB)$.
The same denominator works for a finite sum of row-column observations,
including the trace by summing over matching coordinate rows and columns.

For a fixed-phase period of $p>0$ thresholds, write $M$ for the ordered
period product and $P_r$ for the product of its first $r$ transitions,
with $P_0=I$. For $0\le r<p$, `WordTransfer.wordProduct_append` and the
product of repeated lists give $M^kP_r$ at $d=kp+r$ edges. Apply the
unshifted resolvent to $B=M$ with columns $P_rv$, substitute $x=y^p$ and
multiply by $y^r$. This gives zero coefficients away from the residue.
At $d=kp+r$, the path coefficient is $u M^kP_r\mathbf{1}$ with initial
weight row $u$, and the labeled-cycle coefficient is $\operatorname{tr}(M^kP_r)$.
Subtract the terms of degree below one for paths and below three for
cycles. If $DS=N$ before subtracting the polynomial $T$, then
$D(S-T)=N-DT$. The common denominator $D=\det(I-y^pM)$ has constant term
one and may admit cancellation. The cyclic series closes the fixed-phase
prefix at every admissible length. Residue zero closes whole periods.
At nonzero residue the prefix factor remains, and cyclic labeling need
not be invariant under rotation by $p$.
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

For a finite labeled alphabet $\iota$, use the same fixed $a$, $q$ and $H$.
If $b_l>0$ is the capacity of letter $l$, set $c(l)=\lfloor qb_l\rfloor$
and $T_l=\texttt{heightTransfer}\ a\ H\ (c(l))$. Distinct labels with
the same threshold contribute separately. The baseline private theorem
`CQReplicaRegroupingSupplier.sum_pow_words` takes alphabet type
$\iota$ with classical decidable equality, semiring
$\operatorname{Mat}_{\mathrm{Fin}(H+1)}(\mathbb N)$, map $l\mapsto T_l$
and exponent $d$. For $w:\mathrm{Fin}(d)\to\iota$, `List.map_ofFn`
identifies its ordered word product with
`wordProduct a H (List.ofFn (c ∘ w))`. Thus with $A=\sum_l T_l$,
$A^d$ is the sum of the ordered products over all words of $d$ edges.
[Baseline expansion](../D5/S3/Quantum/Information/MultiEntropy/CQReplicaCoarseGraining.lean)

Cast this identity to rational matrices. By linearity, the path
observation $uA^d\mathbf{1}$ sums the path lattice counts at $d\ge1$,
and $\operatorname{tr}(A^d)$ sums the labeled-cycle counts at $d\ge3$.
Apply the unshifted resolvent with $B=A$ and $x=y$ to the path observation
or the sum of coordinate observations for the trace. Subtract the
corresponding short-length polynomials to set the excluded coefficients
to zero. Both series admit $\det(I-yA)$ as a common denominator with
constant term one and possible cancellation. The same construction works
for any finite family of rational row-column observations and any
nonnegative length cutoff.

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

The vertex denominator Scribe summarizes the partial settlement. The
length-series derivations use the ordered word counts and the frozen
resolvent. [Vertex denominator](../Blueprint/D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/VertexDenominator.md) · [Ordered word counts](../Blueprint/D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/WordTransfer.md) · [Frozen resolvent](../Blueprint/D5/S1/Recurrence/FiniteTransferSeries.md) · [Planning issue](https://github.com/the-omega-institute/trureturing/issues/45743)

## Triage

The compiled theorems and their length-series consequences give a partial
structural and counting answer to the published question.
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
