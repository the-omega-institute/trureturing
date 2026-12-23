---
slug: gao-li-2020-conjecture-6-2
bibkey: gaoli2020sandpileidentity
doi: 10.1016/j.dam.2020.08.028
url: https://arxiv.org/abs/2008.10079v1
triage: theorem
motivation_gids:
  - D5/S3/StatisticalMechanics/Sandpiles/GaoLiWideExclusion.gao_li_conjecture62
---

# Gao–Li Conjecture 6.2

## Problem

For all integers $2\le i\le j$, the strong product $P_i\boxtimes P_j$
has the complete maximal identity property if and only if $i=2$
and either $j=2$ or $j\equiv1\pmod3$.
[Conjecture 6.2, arXiv:2008.10079v1, §6](https://arxiv.org/html/2008.10079v1#S6.Thmtheorem2) · [Preregistration #38868](https://github.com/the-omega-institute/trureturing/issues/38868)

## Motivation

The property asks whether the maximal stable configuration, assigning
$\deg(v)-1$ chips to each nonsink vertex, is the recurrent identity for
every choice of sink. Gao and Li give the width-two classification in
Proposition 6.1.

## Gap

The conjectural direction excludes every ordered pair of dimensions
with $3\le i\le j$. The computations reported in the paper cover
$j\le100$.

## Route

Complete maximal identity forces the total mass $M=7ij-6i-6j+4$ to
annihilate the critical group. The repository proof filters the group
by successive columns. The tridiagonal column block is unimodular
unless $i\equiv2\pmod3$. In the singular case its primitive null
vector and unit minor give a bound of $6i$ on the size of each added
quotient. A spanning-tree lower bound from earlier-parent choices
exceeds the resulting group-order upper bound when $j\ge16$.
The cases $3\le i\le j<16$ are covered by finite comparisons and
modular obstructions.

## Falsifier

A wider ordered grid with membership in the reduced-Laplacian integer
image for every sink would violate the exclusion. A width-two grid
violating the congruence equivalence would violate the classification.

## Evidence

`D5/S3/StatisticalMechanics/Sandpiles/GaoLiWideExclusion.gao_li_conjecture62`
proves the quantified equivalence. The Lean predicate uses the original
degrees and quantifies integer image membership over every sink.
The recurrent-identity interpretation follows from Gao and Li's
Definition 2.1, Lemma 3.1 and Definition 3.2.

## Triage

First-tier external conjecture. Lean proves the width-two classification in
`cmip_width_two`, which establishes Gao and Li's Proposition 6.1
on the conjecture's domain. A separate Lean argument excludes all wider grids. The mass annihilator is a necessary condition for complete
maximal identity. The column filtration and spanning-tree count give
the contradiction for the unbounded range. The Cartesian clique–path
conjecture is a separate question.
[Cartesian companion #26439](https://github.com/the-omega-institute/trureturing/issues/26439)

## ASSUMED-UNVERIFIED

The bounded preregistration search found no earlier proof of the
wider-grid exclusion in its searched sources. Exhaustive publication
priority remains unverified.
[Preregistration #38868](https://github.com/the-omega-institute/trureturing/issues/38868)
