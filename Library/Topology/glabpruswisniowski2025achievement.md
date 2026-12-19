---
bibkey: glabpruswisniowski2025achievement
authors: Szymon Głąb and Franciszek Prus-Wiśniowski
year: 2025
title: Achievement sets — current results and open problems
doi: null
url: https://arxiv.org/abs/2512.17285v1
claim: Section 2 Problem 9 asks the unnormalized positive-measure residue converse for indexed multigeometric achievement sets; it is the same question as Section 5.1 Problem 1 of arXiv 2508.19454v1.
strata_touched:
  - D5/S3/Topology/Measures
license: citation-only
triage: anchor
---

# Multigeometric achievement sets and the residue converse

The fixed arXiv v1 source defines a multigeometric sequence using
positive weakly decreasing coefficients $k_1\geq\cdots\geq k_m>0$.
With ratio $1/n$, its first block is $k_i/n$, not $k_i$.
The Boolean sum set is

$$
\Sigma=\left\{\sum_{i=1}^{m}\varepsilon_i k_i:
\varepsilon_i\in\{0,1\}\right\}.
$$

Repeated coefficient positions are independent choices; only equal sum
values are identified in this set. Section 2, Problem 9 asks whether,
when $n=|\Sigma|$, no $k_i$ is divisible by $n$, and the actual infinite
achievement set has positive Lebesgue measure, the remainders of
$\Sigma$ modulo $n$ must be all of $\{0,\ldots,n-1\}$.
It imposes no greatest-common-divisor-one condition. This is the same
target as [Section 5.1, Problem 1 of Kenyon theorem revisited](glabkula2025kenyon.md).

`D5.S3.Topology.Measures.AchievementResidueConverseRefutation` models the
entire universal implication, retaining the coefficient indexing and
the denominator exponent one. Its closed theorem `result : ¬ claim`
uses $(9,3,3)$ and $n=6$. The block sums are
$\{0,3,6,9,12,15\}$, their residue set is $\{0,3\}$, and the actual
achievement set is $[0,3]$. The proof establishes convergence and both
directions of this interval equality through genuine `HasSum` and the
pinned Mathlib base-six digit expansion, before applying Lebesgue measure.
This describes the Lean assertion; it asserts no publication priority,
official acceptance or exhaustive current-openness clearance.

## Source and scope limits

The complete fixed-v1 TeX source is available. The definition, Boolean
sum formula, surrounding Nitecki theorem and Problem 9 are the passages
used here. The printed Nitecki interval endpoint has a scale mismatch
with the exponent-one sequence convention; that endpoint is not used
as an assumption. The survey's prime-cardinality remark is not used
as a theorem about these unnormalized coefficients.

The source's references to original journal articles are not a claim
that those articles have all been read. The supplied bounded literature
qualification does not establish exhaustive novelty or current openness.
Primitive and normalized coefficient variants remain outside this result.
The note paraphrases the source and reproduces no source files.

## Verified locator

- Fixed primary source: https://arxiv.org/abs/2512.17285v1
- Fixed source archive: https://arxiv.org/src/2512.17285v1
- Fixed PDF: https://arxiv.org/pdf/2512.17285v1
- Section 5, Problem 27: https://arxiv.org/html/2512.17285v1#Thmproblem27
- Section 5, Problem 28: https://arxiv.org/html/2512.17285v1#Thmproblem28

## Sharp exponential decay for achievement self-sums

Section 3, Problem 13 asks whether the first implication of Theorem 12
can use a smaller base than three in its tail condition.
`D5.S3.Topology.Measures.GlabSharpDecay.nullity_threshold` proves that for
every real $c>0$, the decay condition $c^k r_k\to0$ guarantees Lebesgue
nullity of every positive fast-convergent achievement self-sum of total
one exactly when $c\ge3$. With the paper's one-based index $k$, the
$3^k$ ternary prefixes cover the actual self-sum by intervals of length
$2r_k$. Their total length tends to zero for $c\ge3$ by comparison with
$2c^k r_k$.

The middle-thirds series $x_k=2/3^k$ has sum one and tail
$r_k=1/3^k<x_k$. For $0<c<3$, the product $c^k r_k=(c/3)^k$ tends to
zero. Two independent subseries selections give the full ternary digit
alphabet, so the achievement self-sum is $[0,2]$ with Lebesgue measure
two. This refutes the smaller-base weakening of the joint Cantor and
nullity conclusion. Publication priority for the exact threshold is
unverified.
[Theorem 12](https://arxiv.org/html/2512.17285v1#Thmtheorem12) ·
[Problem 13](https://arxiv.org/html/2512.17285v1#Thmproblem13) ·
[Problem dossier](../../Problems/glab-2025-sharp-decay.md)

## Hausdorff-null decompositions and Cantorval sums

Section 3, Problem 16 has an affirmative answer for every infinite
achievement set. For any countable family of Hausdorff gauges tending
to zero at zero, partition a representing absolutely summable sequence
into infinitely recurrent colors. Choose each monochromatic block long
enough that the tail beyond it, multiplied through the gauge by the
number of Boolean prefixes before it, has arbitrarily small total
covering cost. For every proper subfamily of colors, the blocks of any
omitted color give covers at mesh tending to zero. All proper subfamily
sums are null for the specified gauges. Two colors and the gauges
$t^{1/k}$ give the proposed decomposition into two achievable Cantor
sets of Hausdorff dimension zero. The colorings with the simultaneous
cover property form a comeager set.

Problems 11 and 12 each have a positive answer for the interval
clause. For any infinite achievement set, a generalized Ferens
series with blocks $q_n(6,5,4,3,2)$ gives an achievable Cantorval
partner. Its residual mass after block $n$ is
$(2-\delta_n)q_n$, strictly below the last term $2q_n$. Choose
$\delta_n$ so that the gap is smaller than the input's sum of terms
below this residual. Then every term of the merged sequence is
bounded by its tail, and the greedy interval criterion applies.

The Cantorval-sum clauses of Problems 11 and 12 both have negative
answers. There exist an achievable Cantor set and an achievable
Cantorval whose sums with every positive-measure achievement set
are finite unions of intervals. For any positive summable
representation $b$, write $B_{<}(x)$ for its total coefficient
mass below $x$, $M$ for its total mass, and $\ell>0$ for the
measure of its achievement set. Finite-prefix covers give
$B_{<}(x)\geq\ell 2^{-M/x}$. The Cantor example
$a_n=2^{-n}+2^{-4^n}$ and a five-term Ferens construction both
satisfy $(x-A_{<}(x))_+\leq 2^{-1/x^2}$ at small scales. Each
merged sequence therefore satisfies the interval criterion from
some index onward. The proofs are recorded for Lean
formalization. [Proofs and formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1059)

The block pattern and sufficient Cantorval criterion are from
Marchwicki, Nowakowski, and Prus-Wiśniowski. Their Theorem 4.10
establishes a two-summand Lebesgue-null decomposition. Remark 4.12
cites the central Cantor decomposition of intervals into Hausdorff-null
summands. [Ferens criterion and sum results](https://arxiv.org/html/2309.01589v1#S3)

## The First Jones Problem

The sequence $x_n=2^{-n}+(-1)^n3^{-n}$ has a positive-measure Cantor
achievement set. Pairing its terms gives digits
$d4^{-j}+c_d9^{-j}$, where $d=0,1,2,3$ and
$(c_0,c_1,c_2,c_3)=(0,1,-3,-2)$. From pair level two onward each
parent hull has two internal gaps of length $(5/4)9^{-j}$ and one
overlap of length $(15/4)9^{-j}$. The summable total length implies
that almost every point has a finite limiting prefix multiplicity.

On any putative interior interval, choose a subinterval with
the least positive essential multiplicity at a sufficiently late
finite level. The ideal gap positions have odd numerators on the
base-four grid. The ideal overlap positions have numerator two
modulo four. Their differences' 2-adic valuations bound the
number of subsequent levels at which those gaps can meet overlaps
from the finitely many active parents. One can therefore choose
a gap that lowers the multiplicity. The total length of all later
overlaps intersecting that gap is smaller than its length. The
resulting positive-measure drop contradicts essential minimality.

The total length of elementary gaps gives the lower measure bound
$19/36$. The set of points admitting infinitely many expansions
has Hausdorff dimension at most $\log(4)/\log(9)$ by the limsup
cover of the overlap intervals. [Proof and formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1062)

## Finite and unbounded representation multiplicities

Problem 30 has an affirmative answer. There is a strictly decreasing
positive summable sequence whose cardinal function on $\mathbb R$
has range exactly $\mathbb N_0$. Its achievement set is a Lebesgue-null
Cantor set and every finite subset sum has a unique representation.
This refutes the implication asked in Głąb–Marchwicki's Problem 2.12.

The construction encodes each row of two or three binary variables as
a base-five digit. For indices in different blocks, two rows constrain
the sum and difference of their bit differences. These constraints
force any two representations of the same value to differ only within
one finite block in the free variables. Each block admits a fiber whose
free variables are either all zero or have exactly one 1. Blocks of
arbitrary size give every finite multiplicity. The proof and its Lean
target are recorded in the request.
[Original Problem 2.12](https://link.springer.com/article/10.1007/s00025-020-01260-x#FPar20)
[Survey Problem 30](https://arxiv.org/html/2512.17285v1#Thmproblem30)
[Proof and formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1072)

## Loci of infinite representation multiplicity

For a positive summable series, the continuum-multiplicity locus
is empty or contains a Cantor subset in every nonempty relatively
open part of the achievement set. A perfect family in a single
fiber can be thinned to share fixed bits on infinitely many
coordinates. Varying a rapidly decreasing subsequence of those
bits produces a Cantor family of distinct values with continuum
many representations each.

The countably infinite multiplicity locus can be countable and
dense. In a base-five construction with adjacent binary constraints,
each fiber is a family of paths with prescribed transitions.
Infinitely many forced states split a fiber into a product of
finite choices. With finitely many forced states, both directions
of transition appearing infinitely often give continuum many paths.
Countably infinite fibers can occur only for eventually monotone
tails, and such digit outputs are countable. This answers both
clauses of Problem 31.

Both parts of Głąb–Marchwicki's Problem 2.9 have negative answers.
A construction with pairwise sum constraints realizes
$\mathbb N_0\cup\{\aleph_0\}$ as the cardinal-function range.
For the density question, space the digits of that construction
so every positive difference from a designated countably
represented point lies in a gap of the Guthrie–Nymann Cantorval.
Adding the Cantorval then preserves that fiber. The interval
inside the Cantorval and the small subsums of the first sequence
give an open interval of continuum-sized fibers.
[Survey Problem 31](https://arxiv.org/html/2512.17285v1#Thmproblem31)
[Proofs and formalization targets](https://github.com/the-omega-institute/trureturing-requests/issues/1072#issuecomment-7303919351)
[Density counterexample and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1072#issuecomment-7305235188)

## An interval union of two achievable Cantorvals

Problem 20 asks whether two achievable Cantorvals can have a closed interval
as their union. The blocks $(4,3,2)6^{-n}$ for $n\ge1$ give the first
sequence. Prepending $6/5$ to one third of this sequence gives the second.
Both totals are $9/5$. The point $9/10$ belongs to the first achievement set
and lies in the gap between the two scaled copies that make up the second.
The two distinct sets have union $[0,9/5]$.

`D5.S3.Topology.Measures.GlabCantorvalUnion.result` proves compactness and
accumulation by other gaps and by nondegenerate connected components at
every finite gap endpoint directly for both indexed achievement sets,
including the endpoints $0$ and $9/5$ of the exterior rays.
Marchwicki, Nowakowski, and Prus-Wiśniowski's multigeometric criterion
also gives Cantorval type for the first set. Publication priority for
the interval union remains unverified.
[Problem 20](https://arxiv.org/html/2512.17285v1#Thmproblem20) ·
[Survey definition](https://arxiv.org/html/2512.17285v1#S1.p2) ·
[Multigeometric criterion](https://arxiv.org/html/2309.01589v1#S4.Thmtheorem1) ·
[Problem dossier](../../Problems/glab-2025-cantorval-union.md)

## Centered squares for planar achievement sets

Problem 27 asks for sufficient conditions for nonempty interior of a
planar achievement set. Problem 28 asks for a characterization of
$E(p^n,q^n)$ for $p,q\in(0,1)$, using one shared Boolean choice for the
two coordinates of each vector.
[Problem 27](https://arxiv.org/html/2512.17285v1#Thmproblem27) ·
[Problem 28](https://arxiv.org/html/2512.17285v1#Thmproblem28)

For blocks of two vectors with independent Boolean choices, every
normalized signed block sum must lie within sup distance $\delta$ of
its corresponding sign corner. For every $0<q<1$ and $\delta\ge0$,
this guarantees absolute summability. A closed square of radius $r\ge0$
centered at half the total is guaranteed uniformly exactly when
$\delta\le 2q-1$ and $r\le(1-\delta)/(2(1-q))$. The upper bound is
positive throughout that range, including $\delta=2q-1$, and gives
nonempty interior. At $q=1/2$ and $\delta=0$ the largest guaranteed
radius is $1$. For $0<q<1/2$ the unperturbed alternating axes with
$\delta=0$ already miss the center. More generally, above the threshold
the first block can be scaled by $1+d$ and every later block by $1-d$,
where $d=\min(\delta,q)$, to make the first signed coordinate outweigh
its tail. The threshold for interior anywhere and the shared-digit
classification are separate questions.

Rempe-Gillen and Urbański's *Non-autonomous conformal iterated function
systems and Moran-set constructions*, fixed arXiv v4, §2, gives coding
via intersections of shrinking cylinders. The first definition in §2 requires
disjoint branch interiors, which may overlap in the square cover.
[Non-autonomous system definition](https://arxiv.org/html/1210.7469v4#S2.Thmthm1) ·
[Projection lemma](https://arxiv.org/html/1210.7469v4#S2.Thmthm4)

Hare and Sidorov's *On a family of self-affine sets: topology,
uniqueness, simultaneous expansions*, fixed arXiv v4, Theorems 1.1–1.2
and §3.1, treats interior for stationary two-branch systems with shared
signs. Theorem 1.1 explicitly credits Dajani, Jiang and Kempton,
*Self-affine sets with positive Lebesgue measure*, Indagationes
Mathematicae 25 (2014), 774–784, reference [2]. The authors' manuscript
states its Theorem 1.1 for ordered distinct bases $1<\beta_1<\beta_2<1+C$
with $C\approx 0.05$, using a single sequence of signs for both expansions.
[Theorem 1.1](https://arxiv.org/html/1410.4101v4#S1.Thmthm1) ·
[Reference [2]](https://arxiv.org/html/1410.4101v4#bib.bib2) ·
[Stationary covering](https://arxiv.org/html/1410.4101v4#S3.SS1) ·
[Dajani–Jiang–Kempton DOI](https://doi.org/10.1016/j.indag.2014.04.009) ·
[Authors' manuscript](https://hdl.handle.net/10023/7718)

Kovač's *On the set of points represented by harmonic
subseries*, fixed arXiv v3, §4, constructs interior for specific
harmonic subseries by block choices. Kula and Nowakowski's
*Achievement sets of series in the plane*, fixed arXiv v1, §3,
uses alternating dyadic axis terms to realize a square. Multiplying
their example by two gives the scale used here at $q=1/2$ and
$\delta=0$.
[Harmonic subseries](https://arxiv.org/html/2405.07681v3#S4) ·
[Axis terms](https://arxiv.org/html/2312.08155v1#S3.I2.i1)

Bartoszewicz and Głąb's *Achievement sets on the plane—Perturbations of
geometric and multigeometric series*, Chaos, Solitons & Fractals 77
(2015), 84–93, studies planar series and their coordinate projections.
The abstract singles out a geometric coordinate sequence and a
permutation in the other coordinate. The full article remains unchecked.
[Publisher DOI](https://doi.org/10.1016/j.chaos.2015.05.001) ·
[Abstract](https://ideas.repec.org/a/eee/chsofr/v77y2015icp84-93.html)

The bounded prior-art screen covered the fixed full texts by
Rempe-Gillen–Urbański, Hare–Sidorov, Kovač, and Kula–Nowakowski.
Those texts supply the related results above. The exact uniform
perturbation threshold and radius were unlocated in that scope.
Publication priority remains unverified.

## Small-ratio distance center of the geometric adjoint

Section 7, Problem 35 asks for the center of distances of the adjoint
of the geometric achievement set $E(q^n)$ for $0<q<1/2$.
The sequence starts at exponent one and has total $q/(1-q)$.
The normalized geometric model fills the odd-order open gaps,
retains the segment endpoints, and removes the even-order open gaps.

For $0<q\le1/4$,
`D5.S3.Topology.Measures.AdjointCantorvalDistance.Classification.all_distance_formula`
computes the entire normalized distance center. Its greatest distance
is $1/2-q+q^2/(2(1+q))$. The theorem `literal_all_distance_formula`
uses actual one-based subseries sums and the odd-order gap filling to
give the literal center, obtained by multiplication by $q/(1-q)$
using Fact 2.1 of Jastrzębski–Marchwicki. Their Lemma 8.3 supplies
the compact recurrence after rescaling. The complete small-ratio
equality uses the exact variable-distance upper-band converse and
the necessary symmetric truncation endpoints. This is partial
progress on Problem 35, whose full range extends to $q<1/2$.
[Problem 35](https://arxiv.org/html/2512.17285v1#Thmproblem35) ·
[Geometric Cantorval construction and small-ratio results](../Analysis/jastrzebski2026center.md)
