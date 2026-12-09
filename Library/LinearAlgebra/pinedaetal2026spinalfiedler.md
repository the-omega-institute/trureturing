---
bibkey: pinedaetal2026spinalfiedler
authors: Santiago Pineda Montoya; Edisson Gallego González; Jaiberth Porras Barrera; Johan Heriberto Rúa Muñoz
year: 2026
title: "When the branches fit inside the diameter: extremal entries of Fiedler vectors on trees"
doi: 10.48550/arXiv.2612.02764
url: https://arxiv.org/abs/2612.02764v1
claim: "Question 9.1 asks whether Theorem A extends to arbitrary positive edge weights or to weights constant along each pendant path. Question 9.2 asks the corresponding extremal-distance question for compact metric trees with a diametral spine."
strata_touched:
  - D5/S3/Combinatorics/SpectralGraph/SpinalWeightedFiedlerRefutation
  - D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Question92
license: citation-only
triage: anchor
---

# Weighted Fiedler extrema on spinal trees

## Verified locator

DOI: 10.48550/arXiv.2612.02764

Source: https://arxiv.org/abs/2612.02764v1

Definition 1.1 and Theorem A are in Section 1.2. Questions 9.1 and 9.2 are on page 17 of v1.

## Source and interpretation

A spine is a diametral path containing every vertex of degree at least three
(Definition 1.1). Theorem A asserts that for every Fiedler vector of an unweighted
spinal tree, every global maximum and every global minimum are at a distance
equal to the diameter. Both distance and diameter count edges. Lemma 2.1(b)
describes the off-spine components as pendant paths attached to that spine.
[Sections 1 and 2](https://arxiv.org/pdf/2612.02764v1)

> Does Theorem A hold for spinal trees with arbitrary positive edge weights, or
> at least for weights that are constant along each pendant path?

In the weighted extension, the spectral operator is the weighted combinatorial
Laplacian on vertices with counting measure. The graph distance and diameter
retain their edge-count definitions. [Question 9.1](https://arxiv.org/pdf/2612.02764v1)

Lin and Shirazi's Type I construction realizes a Fiedler vector with opposite
signs on two branches and zero on a third. Their Algorithm 2.13 assigns least
Dirichlet eigenvalue one to the two nonzero branches and allows the zero branch
to have least Dirichlet eigenvalue at least one. Scaling all the unit weights on
the zero branch by a common factor meets that threshold while preserving
constant weights along the branch. This gives the spectral mechanism for both
parts of Question 9.1. The exact integer-weight example uses an independent
Rayleigh certificate. [Definition 2.1, Algorithm 2.13 and Theorem 2.14](https://arxiv.org/abs/2410.09736v1)


## Metric trees

Question 9.2 asks whether, on a compact metric tree with a diametral
path through every branching vertex, the global extrema of every
first nonzero Kirchhoff eigenfunction realize the metric diameter.
Its preceding paragraph describes continuity and Kirchhoff vertex
conditions and mentions cosine path and pendant responses. It cites
Kennedy and Rohleder's result for metric stars (arXiv:2003.14335v4,
Proposition 4.12). [Question 9.2](https://arxiv.org/html/2612.02764v1#S9.Thmtheorem2)

The finite, nontrivial, real arc-length model uses the negative edgewise
second derivative with continuous values and the zero sum of outgoing
first derivative traces at every vertex. The extremum comparison includes
all pairs of maximum and minimum graph points, including edge interiors
and ties. [Problem dossier](../../Problems/pineda-etal-2026-question-9-2-metric-tree-kirchhoff.md)
