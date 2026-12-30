---
bibkey: choe2003rayleigh
authors: Youngbin Choe and David G. Wagner
year: 2003
title: Rayleigh Matroids
doi: null
url: https://arxiv.org/abs/math/0307096v3
claim: The minor-count balance condition gives pairwise negative correlation in finite uniform basis measures; positive basis weights define the corresponding finite probability space.
strata_touched:
  - D5/S3/Combinatorics/Matroids/BasisMeasures/ContractionCounts
license: citation-only
triage: anchor
---

# Finite basis measures and pairwise negative correlation

## Verified locator

Source: https://arxiv.org/abs/math/0307096v3

The fixed edition is dated September 5, 2003. Its first printed page defines
negative correlation through counts of bases of contraction/deletion minors
and defines a balanced matroid by requiring negative correlation in every
minor. For independent prescribed elements, the number of original bases
containing those elements equals the number of bases of their contraction.
This identifies the counting inequality with the pair-event inequality in
the uniform basis measure.

Printed page 8 explicitly defines a finite probability space on bases, giving
each basis its positive monomial weight divided by the basis generating
polynomial. Taking every element weight to be one gives the uniform measure.
The discussion concerns negative correlation of increasing events with
disjoint support. The earlier literature discussion credits the classical
negative association result for balanced matroids to Feder and Mihail.

The Lean result formalizes the pairwise counting consequence, including
dependent pairs and loops. It does not formalize all increasing events,
weighted Rayleigh inequalities or the paper's structural classification
results. Its contraction lemma constructs the actual union/difference
bijection on native matroid bases. Its probability interpretation is limited
to finite carriers; its more general natural-number inequality uses the
standard Set.ncard convention on infinite sets.

The paper is cited without redistributing its PDF. This note concerns the
finite basis measure and its event correlations.
