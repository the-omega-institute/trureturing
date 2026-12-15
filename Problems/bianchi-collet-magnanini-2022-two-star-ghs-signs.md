---
slug: bianchi-collet-magnanini-2022-two-star-ghs-signs
bibkey: bianchicolletmagnanini2022ghs
doi: 10.30757/ALEA.v19-64
url: https://arxiv.org/abs/2107.08889v2
triage: theorem
motivation_gids:
  - D5/S3/StatisticalMechanics/TwoStarGhsSignNecessityRefutation.result
---

# Negative wedge interactions can satisfy the two-star GHS inequality

## Problem

Alessandra Bianchi, Francesca Collet and Elena Magnanini ask in Remark 3.11
of *The GHS and other correlation inequalities for the two-star model*
whether the sufficient conditions in Theorem 3.10 are necessary.

> The above theorem provides sufficient conditions for the validity of the
> GHS inequality, and it is then natural to wonder whether they are also
> necessary.

This is the opening sentence of Remark 3.11 in arXiv:2107.08889v2,
TeX lines 887–890. The [admitted Lean4Human question](https://lean4human.org/api/v1/problems/L4H-20261211-062008-DF1E-TwoStarThirdCumulantSignForcesNonnegativeParameters)
asks whether for every positive vertex count, real symmetric wedge
coefficients and real edge fields, nonpositive third edge cumulants for
all triples imply that all pair coefficients and fields are nonnegative.
The ordered sum counts each unordered wedge twice and uses the factor
one over twice the vertex count. The cumulant quantifier includes
triples with repeated edges.

## Motivation

The proposed converse would recover signs of the underlying interaction
and field parameters from the signs of the third moments after centering
the edge indicators.

## Gap

The literature note records the source and its definitions. The adjacent
Section 4 conjecture has its own refutation with a positive triangle
coefficient and a positive third cumulant. Remark 3.11 instead concerns
the necessity of the signs in the two-star interaction. The formal
conclusion here answers the admitted necessity question.

## Route

For a finite symmetric interaction matrix $J$ and fields $h$, express
the energy as half the ordered interaction sum plus the field sum.
The energy change under complementation is
$\sum_i (h_i+\tfrac12\sum_j J_{ij})(1-2x_i)$.
It vanishes for every configuration exactly when
$2h_i+\sum_j J_{ij}=0$ at each index. The empty configuration and
singletons give the necessary direction. The sufficient direction
applies on three vertices with $J_{ij}=-1/3$ on wedges and field
$1/3$ on each edge, since there are two wedges incident to each edge.
This is the source's interaction coefficient −1 with normalization
by the vertex count. Complementation preserves the Gibbs probabilities.
Each edge has mean 1/2. Complementation negates the product of any three centered
edge indicators while preserving its expectation, so its expectation
is zero. This is the third joint cumulant, also for repeated edges.
The edges {0,1} and {0,2} demonstrate a negative wedge coefficient.

## Falsifier

The counterexample requires a symmetric wedge interaction with a negative
coefficient on an actual wedge and nonpositive third cumulants for every
edge triple. A mismatch in the wedge normalization or any positive third
cumulant for the stated three-vertex Gibbs law would invalidate the witness.

## Evidence

The Lean module `D5.S3.StatisticalMechanics.TwoStarGhsSignNecessityRefutation`
proves `result : ¬ claim`. Its axiom closure is `propext`,
`Classical.choice` and `Quot.sound`. The Blueprint derives the complement
identity in the same normalization and explains why it applies to
repeated edges.

## Triage

The theorem gives a kernel-checked counterexample to the necessity
question as posed. The proof uses the field balance characterization and the resulting
third-moment identity for every triple in the witness. The general
energy characterization was [registered before its probe](https://github.com/the-omega-institute/trureturing/issues/44427#issuecomment-7720434900).

### What the settlement shows

The proved witness has all edge marginals equal to 1/2. It shows that
the interaction signs in Theorem 3.10 need not follow from GHS.
The sufficient direction is the paper's Theorem 3.10. The description
of the full parameter region satisfying the GHS inequalities remains
open here.

## ASSUMED-UNVERIFIED

Whether an earlier publication gives the same counterexample remains
unverified. The witness has positive fields, so the question of whether
GHS alone forces nonnegative fields remains open here.
