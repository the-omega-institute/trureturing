---
bibkey: durrschnabel2026relative
authors: Dominik Dürrschnabel, Jędrzej Hodor, Piotr Micek, Gerd Stumme, William T. Trotter
year: 2026
title: Relative Dimension of Posets
doi: 10.48550/arXiv.2609.05166
url: https://arxiv.org/html/2609.05166v1#S4.p8.1
claim: "Question 4 asks whether a uniform upper bound on the relative dimension of each block bounds the relative dimension of the whole poset."
strata_touched:
  - D5/S3/Combinatorics/Poset/AtlasThickness/DimensionLower
license: citation-only
triage: anchor
---

# Relative Dimension of Posets

## Verified locator

The authors pose Question 4 in §4 of arXiv:2609.05166v1.

> Is there a function $f$ such that for every poset $P$, if all its blocks
> have relative dimension at most $d$, then the relative dimension of $P$
> is at most $f(d)$?

The introductory paragraph in §4 assumes a connected cover graph
and defines the blocks as the induced subposets on maximal 2-connected
vertex sets. Sections 1.1, 1.3 and 1.4 specify finite posets,
local realizers and relative dimension. The average is the total
number of occurrences of vertices in a local realizer divided by the
number of vertices of the poset, with value zero on the empty poset.
The local realizer jointly covers every pair and supplies both
orientations for each incomparable pair.
[Question 4](https://arxiv.org/html/2609.05166v1#S4.p8.1) ·
[Original version](https://arxiv.org/abs/2609.05166v1) ·
[arXiv DOI](https://doi.org/10.48550/arXiv.2609.05166) ·
[Source license](https://arxiv.org/licenses/nonexclusive-distrib/1.0/)

## Finite-field constructions

The binary construction uses two copies of $\mathbb F_2^{2k}$ with
cross comparisons at dot product $1$. For a zero-dot-product rectangle,
the two spans are orthogonal, bounding the product of its side sizes.
The affine construction uses points and nonvertical lines in
$\mathbb F_p^2$, with cross comparisons at nonincidence. Two distinct
points share at most one line, so their incidences cannot form a full
$2$-by-$2$ rectangle. Each rectangle argument bounds the number of
reversals in a partial linear extension by its size times an explicit
factor.

The binary proof pads with an antichain and recovers cost from
minimum-occurrence leaves. The later affine proof pads with a chain and
sums cost over disjoint rank slices of pendant chains. Each gives
connected counterexamples for every $d>2$ and arbitrary global
relative dimension. The affine proof also gives the $d=2$ endpoint
via ordinary dimension, with $8$ as a sufficient uniform bound.
Bridge blocks, when included, have relative dimension $1$.
[Both proofs and the endpoint](../../Problems/durrschnabel-et-al-2026-relative-dimension-blocks.md#route)

## Attribution and related work

Dürrschnabel, Hodor, Micek, Stumme and Trotter pose the question.
Their Theorem 3 already establishes unbounded relative dimension on
height-two posets, and §1.4 already illustrates chain padding of the
average. The binary proof above is the earlier local construction,
and the affine proof is a follow-up on the same question. The
preregistration identifies both as preexisting when it sets the
verification target at $d=3$.
[Source Theorem 3](https://arxiv.org/html/2609.05166v1#Thmtheorem3) ·
[Source padding example](https://arxiv.org/html/2609.05166v1#S1.SS4) ·
[Preregistration under #37201](https://github.com/the-omega-institute/trureturing/issues/37201#issuecomment-7302016676)

Kim et al. represent the cross reversals of partial linear extensions
with difference graphs, whose neighborhoods on each side are nested.
The rectangle arguments use this order property. The endpoint uses
Trotter, Walczak and Wang's ordinary-dimension theorem, which adds at
most two to a uniform bound on ordinary block dimension.
[Kim et al., §3](https://arxiv.org/html/1803.08641#S3) ·
[Trotter, Walczak and Wang, Theorem 1](https://arxiv.org/html/1505.08162v4#Thmtheorem1)

Bosek, Grytczuk and Trotter prove that local dimension, the minimum
maximum occurrence, is unbounded even when block local dimension is
at most $3$. A lower bound on a maximum gives no lower bound on the
mean. Smith and Trotter's fractional local dimension measures a
maximum weighted occurrence. Mészáros, Micek and Trotter give a
uniform block bound for Boolean dimension.
[Local dimension, Theorem 1.4](https://arxiv.org/html/1712.06099v3#S1.Thmtheorem4) ·
[Fractional local dimension](https://arxiv.org/html/1906.05839v2) ·
[Boolean dimension, Theorem 2.2](https://arxiv.org/html/1801.00288v3#S2.Thmtheorem2)

The bounded public literature search found neighboring results in
arXiv and Crossref and no exact solution in the returned records.
The broader Crossref and MathOverflow queries returned HTTP 429.
Public priority and the optimal uniform bound at $d=2$ remain
unverified.
[arXiv version history](https://arxiv.org/abs/2609.05166) ·
[Crossref title query](https://api.crossref.org/works?query.bibliographic=Relative%20Dimension%20of%20Posets%20D%C3%BCrrschnabel%20Hodor%20Micek%20Stumme%20Trotter&rows=8)
