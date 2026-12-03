---
slug: schmidt-tura-2026-problem-82
bibkey: schmidttura2026thresholdinertia
doi: 10.48550/arXiv.2612.02794
url: https://arxiv.org/abs/2612.02794v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem82.problem82_three_levels
  - D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem82.problem82_four_levels
---

# Schmidt–Tura Problem 8.2

## Problem

> Problem 8.2. For h ∈ {2, 3, 4}, determine the minimal signatures (t₁, s₁, …, tₕ, sₕ) with i₊(D) ≥ 2.

The two results here resolve the three- and four-level cases. The two-level case is addressed by the separate Conjecture 8.3 result. [arXiv:2612.02794v1, §8, p. 19](https://arxiv.org/pdf/2612.02794v1#page=19) · [Two-level result](https://github.com/the-omega-institute/trureturing/pull/39049)

| Source clause | Lean counterpart |
| --- | --- |
| Three or four levels | Six or eight natural coordinates in creation order, with every coordinate positive on the signature domain. |
| Connected threshold graph of a signature | The sigma type has exactly the prescribed cell sizes. The later cell's parity gives adjacency, including within each cell. The final cell is nonempty and dominating. |
| i₊(D) ≥ 2 | The real shortest-path distance matrix is Hermitian. The count filters its indexed eigenvalues by strict positivity, retaining multiplicity. |
| Minimal signatures | `Minimal Qualifies` uses the pointwise order and includes positivity in qualification. Membership in the explicit list is equivalent to this predicate. |
| Upward closure | Over all positive signatures, having at least two strictly positive distance eigenvalues is equivalent to coordinatewise dominance of some listed row. |

## Motivation

The authors' searches stopped at coordinate bounds 9 and 5 for three and four levels respectively. Those searches produced minima at their bounds.

## Gap

Completeness requires a uniform upper bound of one strictly positive distance eigenvalue on the entire complement of the upward cones.

## Route

Apply the graph-to-dual positive-count identity reused from Problem 8.4. With k levels, the dual positive index is the distance count plus k − 1. Subtract two from the first and last diagonal coordinates and use √2 between consecutive coordinates. The finite principal matrix of a box keeps the original coordinates and couplings. Its strict positive index plus the number of unbounded coordinates bounds the dual positive index throughout the box. Subtracting each generator's upward cone from the unbounded box computes a finite cover of the full complement. Exact integral congruences certify the inertia at every generator and box top. They retain singular cases because diagonal weights can be zero.

## Falsifier

Any positive signature for which the spectral threshold and dominance disagree, or any comparable pair of distinct listed rows, would disprove the corresponding classification.

## Evidence

The two Lean endpoints give the lists of 47 and 76, the minimality biconditionals and the full upward-closure biconditionals. The complement certificates have 26 and 46 boxes. [Lean source](../D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem82.lean) · [Preregistration #39241](https://github.com/the-omega-institute/trureturing/issues/39241) · [Reused inertia identity #39111](https://github.com/the-omega-institute/trureturing/pull/39111)

## Triage

The inertia identity generalizes across level counts. The explicit generators and box certificates here apply at three and four levels.

## ASSUMED-UNVERIFIED

Historical priority and complete forward-citation coverage remain unverified.
