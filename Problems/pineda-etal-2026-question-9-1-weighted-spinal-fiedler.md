---
slug: pineda-etal-2026-question-9-1-weighted-spinal-fiedler
bibkey: pinedaetal2026spinalfiedler
doi: 10.48550/arXiv.2612.02764
url: https://arxiv.org/abs/2612.02764v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/SpectralGraph/SpinalWeightedFiedlerRefutation
---

# Pineda et al. Question 9.1 on weighted spinal trees

## Problem

Pineda Montoya, Gallego González, Porras Barrera and Rúa Muñoz,
*When the branches fit inside the diameter: extremal entries of Fiedler vectors
on trees*, arXiv:2612.02764v1, §9, p. 17, ask:

> Does Theorem A hold for spinal trees with arbitrary positive edge weights, or
> at least for weights that are constant along each pendant path?

Theorem A quantifies over every Fiedler vector of a spinal tree and every pair
consisting of a global maximum vertex and a global minimum vertex. It asserts
that their distance equals the diameter. A spine is a diametral simple path
through every vertex of degree at least three. In the weighted extension the
operator is the weighted combinatorial Laplacian with counting measure on
vertices. Distances and diameter count edges. The restricted extension requires
a spine along whose attached pendant paths the weights are constant on each path.

## Motivation

The two extensions ask how much freedom in positive edge weights preserves the
extremal distance conclusion. [Preregistration #39075](https://github.com/the-omega-institute/trureturing/issues/39075)
fixes the witness and the spectral certificate under the Tier 1 route.

## Gap

The preregistered repository, arXiv and Crossref searches found no published
explicit answer to the named question in the scope searched. Lin and Shirazi
already supply the Type I spectral mechanism in arXiv:2410.09736v1,
Definition 2.1, Algorithm 2.13 and Theorem 2.14. Their result yields the
counterexample by specialization. The contribution here is the explicit
answer to Question 9.1 and its direct exact Lean verification.

## Route

Use the tree with edges 01, 12, 03 and 04, with weights 4, 4, 1 and 1.
The path 2–1–0–3 is a spine of length three, and the only attached pendant
path is the single edge 04. The vector (0, 0, 0, 1, −1) has coordinate sum
zero and eigenvalue one. For a vector (a, b, c, d, e) of coordinate sum zero,
write E for its Laplacian energy. The identity

```text
56(E − ‖x‖²) = 8(7a − 3b + c)² + 5(8b − 5c)² + 35c²
```

gives the Rayleigh lower bound at one, attained by the displayed vector.
Its unique maximum and minimum are vertices 3 and 4, at distance two.

In Lin–Shirazi's construction, vertex 0 is characteristic. The positive and
negative branches each have grounded Dirichlet matrix [1]. The zero branch
0–1–2 has grounded matrix with rows (8, −4) and (−4, 4), with least
eigenvalue 6 − 2√5 > 1. Their Type I construction therefore gives the same
Fiedler value.

## Falsifier

Failure of positivity, spine or pendant-path admissibility, the Rayleigh
lower bound, or the strict distance inequality would invalidate this witness.
Each of these conditions is used in the Lean proof.

## Evidence

`D5/S3/Combinatorics/SpectralGraph/SpinalWeightedFiedlerRefutation.result`
has literal type `Not claim`, where `claim` is the constant-pendant-path
extension on finite trees with at least two vertices. An unrestricted
extension would apply to every tree in the restricted domain, so it would
imply the refuted proposition. A supplemental Lean check verifies that
implication and the resulting unrestricted negation.

## Triage

`theorem`.

### What the settlement shows

- Proved by `D5/S3/Combinatorics/SpectralGraph/SpinalWeightedFiedlerRefutation.result`.
  Constancy along each attached pendant path permits this witness. Its
  extrema lie on the unit branches while the longer zero-valued branch
  determines the diameter.
- Exact calculation. The zero branch has Dirichlet characteristic polynomial
  t² − 12t + 16, so its least eigenvalue is 6 − 2√5 > 1. The two unit
  branches each have Dirichlet eigenvalue one.
- Proved in the source, Theorem A. The conclusion holds with all weights
  equal to one. A common positive weight scales the Laplacian and its
  eigenvalues by that weight and preserves its eigenvectors and edge-count
  distances, so the same conclusion holds with globally constant weights.
- Open here. The source's unweighted results retain their hypotheses.
  Question 9.2 concerns a metric-tree Laplacian with arc-length distance
  and remains outside this settlement.

## ASSUMED-UNVERIFIED

Global literature completeness and publication priority remain unverified.
