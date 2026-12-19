---
bibkey: courtielmelczermishnaraschel2017weightedwalks
authors: Julien Courtiel, Stephen Melczer, Marni Mishna, Kilian Raschel
year: 2017
title: "Weighted Lattice Walks and Universality Classes"
doi: 10.1016/j.jcta.2017.06.008
url: https://arxiv.org/abs/1609.05839v2
claim: "Conjecture 21 asserts that a positive weighting whose origin-walk series is a scalar rescaling of the unweighted series is central and satisfies the all-step exponential formula for those scales."
strata_touched:
  - D5/S1/Words/LatticePaths/CourtielConjecture21Refutation
license: citation-only
triage: anchor
---

# Weighted Lattice Walks and Universality Classes

## Verified locator

Journal of Combinatorial Theory, Series A 152 (2017), pp. 255–302. The
page and equation references below follow arXiv v2.
[Journal record](https://doi.org/10.1016/j.jcta.2017.06.008) · [Author manuscript](https://hal.science/hal-01368786v2/document) · [arXiv v2](https://arxiv.org/abs/1609.05839v2)

The model uses a finite step set of integer vectors. Definition 12 on p. 23
defines centrality by equal length, equal start, and equal end. Equations
(34) and (35) on p. 28 sum over orthant walks from the origin, with each
appearance of a step contributing its weight. Proposition 18 on p. 29
derives the variable substitution in equation (36) from exponential step
weights.

Conjecture 21 on p. 30 asks for the converse for any step set with positive
weights. Its conclusion includes centrality and the exponential formula
for every step, with the constants in the substitution. The conjecture
states no interior reachability condition. Theorem 13 on p. 23 separately
invokes geometric non-singularity. The conjecture credits Lecouvey and
Tarrago with the root-system case.

[Primary PDF, Definition 12](https://arxiv.org/pdf/1609.05839v2#page=23) ·
[Equations (34)–(35)](https://arxiv.org/pdf/1609.05839v2#page=28) ·
[Proposition 18 and Equation (36)](https://arxiv.org/pdf/1609.05839v2#page=29) ·
[Conjecture 21](https://arxiv.org/pdf/1609.05839v2#page=30)

## Candidate formalization

The candidate formalization uses an axis on which all origin paths have
weight one. Two legal loops from an interior vertex have equal length
and distinct weights. This distinguishes the starting-point scopes of
the series and centrality. See the [problem dossier](../../Problems/courtiel-2017-conjecture-21-weighted-lattice-walks.md).
