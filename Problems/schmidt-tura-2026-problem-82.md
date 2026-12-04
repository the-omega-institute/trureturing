---
slug: schmidt-tura-2026-problem-82
bibkey: schmidttura2026thresholdinertia
doi: 10.48550/arXiv.2612.02794
url: https://arxiv.org/abs/2612.02794v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraThresholdInertia.two_positive_iff_listed
  - D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem82.problem82_three_levels
  - D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem82.problem82_four_levels
---

# Schmidt–Tura Problem 8.2

## Problem

> Problem 8.2. For h ∈ {2, 3, 4}, determine the minimal signatures (t₁, s₁, …, tₕ, sₕ) with i₊(D) ≥ 2.

The three theorem members together resolve all three level counts. The two-level case follows from Conjecture 8.3 by the antichain argument below. [arXiv:2612.02794v1, §8, p. 19](https://arxiv.org/pdf/2612.02794v1#page=19) · [Two-level result](https://github.com/the-omega-institute/trureturing/pull/39049)

| Source clause | Lean counterpart |
| --- | --- |
| Two, three or four levels | Four, six or eight natural coordinates in creation order, with every coordinate positive on the signature domain. |
| Connected threshold graph of a signature | The sigma type has exactly the prescribed cell sizes. The later cell's parity gives adjacency, including within each cell. The final cell is nonempty and dominating. |
| i₊(D) ≥ 2 | The real shortest-path distance matrix is Hermitian. At two levels, `TwoPositive` asks for two distinct indices of the strictly positive eigenvalue family. At three and four levels, the count filters indexed eigenvalues by strict positivity. Both formulations count multiplicity. |
| Minimal signatures | At three and four levels, `Minimal Qualifies` uses pointwise order and includes positivity in qualification. At two levels, the antichain argument establishes the same minimality property for positive quadruples satisfying `TwoPositive`. |
| Upward closure | Over all positive signatures, having at least two strictly positive distance eigenvalues is equivalent to coordinatewise dominance of some listed row. |

## Motivation

The authors' searches stopped at coordinate bounds 9 and 5 for three and four levels respectively. Those searches produced minima at their bounds.

At two levels the fifteen minimal signatures are

```
(1,1,1,9) (1,1,2,4) (1,1,3,3) (1,2,1,7) (1,3,1,6)
(1,5,1,5) (2,1,1,5) (3,1,1,3) (3,3,1,1) (4,2,1,1)
(5,1,1,2) (5,1,5,1) (6,1,3,1) (7,1,2,1) (9,1,1,1)
```

## Gap

At three and four levels, completeness requires a uniform upper bound of one strictly positive distance eigenvalue on the entire complement of the upward cones.

## Route

For two levels, write M for the fifteen positive quadruples above. The frozen theorem `SchmidtTura.two_positive_iff_listed` applies to every positive quadruple in creation order. Its predicate `Listed` expresses entrywise domination of an element of M, with comparisons to one implicit from positivity. The predicate `TwoPositive` requires two distinct indices with strictly positive eigenvalues, counting multiplicity. A coordinatewise comparison of all 210 ordered pairs of distinct rows gives zero comparable pairs. Every qualifying x dominates some r in M, and r itself qualifies by the reverse implication. Minimality of x forces x = r. Conversely, if r is in M and a qualifying y satisfies y ≤ r, it dominates some s in M. Then s ≤ y ≤ r, so incomparability forces s = r and hence y = r. Thus M is exactly the set of minimal qualifying two-level signatures. [Frozen two-level theorem](../Blueprint/D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraThresholdInertia.md)

For three and four levels, apply the graph-to-dual positive-count identity reused from Problem 8.4. With k levels, the dual positive index is the distance count plus k − 1. Subtract two from the first and last diagonal coordinates and use √2 between consecutive coordinates. The finite principal matrix of a box keeps the original coordinates and couplings. Its strict positive index plus the number of unbounded coordinates bounds the dual positive index throughout the box. Subtracting each generator's upward cone from the unbounded box computes a finite cover of the full complement. Exact integral congruences certify the inertia at every generator and box top. They retain singular cases because diagonal weights can be zero.

## Falsifier

Any positive signature for which the spectral threshold and dominance disagree, or any comparable pair of distinct listed rows, would disprove the corresponding classification.

## Evidence

The frozen two-level theorem gives the upward closure of the fifteen patterns, whose pairwise incomparability gives the minimality equivalence above. The other two Lean endpoints give the lists of 47 and 76, the minimality biconditionals and the full upward-closure biconditionals. The complement certificates have 26 and 46 boxes. [Lean source](../D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem82.lean) · [Preregistration #39241](https://github.com/the-omega-institute/trureturing/issues/39241) · [Reused inertia identity #39111](https://github.com/the-omega-institute/trureturing/pull/39111)

## Triage

The inertia identity generalizes across level counts. The explicit generators and box certificates here apply at three and four levels. The two-level case reuses the fifteen-pattern classification.

## ASSUMED-UNVERIFIED

Historical priority and complete forward-citation coverage remain unverified.
