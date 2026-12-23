---
slug: schmidt-tura-2026-problem-84
bibkey: schmidttura2026thresholdinertia
doi: 10.48550/arXiv.2612.02794
url: https://arxiv.org/abs/2612.02794v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem84.problem84
---

# Schmidt–Tura Problem 8.4

## Problem

> Problem 8.4. Is it true that i₊(D(G)) ≤ ⌊(n + 4)/6⌋ for every connected threshold graph G on n vertices?

[Schmidt–Tura, arXiv:2612.02794v1, §8, p. 19](https://arxiv.org/pdf/2612.02794v1#page=19)

| Source clause | Lean counterpart |
| --- | --- |
| Every graph on n vertices | An arbitrary simple graph on a finite vertex type in any universe. Its order is the cardinality of that type. |
| Connected and threshold | For order at least two, the nonempty creation runs and the surjective cell representation agree in both directions. The other branch handles subsingleton vertex sets. |
| Distance matrix | Entrywise cast to the reals of the simple graph's shortest-path distance. |
| Number of positive eigenvalues | Cardinality of the strictly positive entries of the Hermitian eigenvalue family, including multiplicities. |
| Floor of (n + 4)/6 | Natural-number division. |

For the forward correspondence, map vertices to the indices of their maximal constant creation runs, counting from zero. The bit of the later vertex is the parity of the larger cell index, including when the vertices share a run. Conversely, concatenate arbitrary enumerations of the nonempty fibers in increasing index order. The parity rule determines the isolated or dominating step and gives precisely the starting graph. The final cell is odd and makes the graph connected. The paper uses n ≥ 2. The theorem also gives zero positive eigenvalues on a subsingleton carrier.

## Motivation

The source gives a bound by the number of levels and reports examples and finite checks for the order bound. Problem 8.4 asks for a bound independent of the number of levels.

## Gap

The dual inertia identity alone leaves the count of nonpositive eigenvalues of the dual uncontrolled. The order bound requires relating that count to the sizes of the cells.

## Route

Discount the two endpoint cell sizes by two and use a constant coupling of square root of two. The deficit of a diagonal entry d is 3 − d. A positive-pivot stretch has deficit at most two. The first failed positive pivot gives a nonpositive direction. Skip one coordinate to separate it from the next direction. The resulting nonpositive subspace and the deficit accounting give a total deficit bound of six per nonpositive eigenvalue plus two. The proof transports the distance positive count to this concrete dual by a quadratic-form calculation at zero.

## Falsifier

A finite connected threshold graph with more than the floor of (n + 4)/6 strictly positive distance eigenvalues would refute the claim. A failure of the pivot bound or the inertia identity at zero would invalidate the corresponding proof step.

## Evidence

The graph bound and its tridiagonal estimate are checked with the pinned Lean toolchain. The graph theorem proves the positive-count transport needed at zero. [Graph module](../D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem84.lean) · [Tridiagonal estimate](../D5/S3/Combinatorics/Graph/SpectralBounds/ThresholdDualDeficit.lean) · [Preregistration #39093](https://github.com/the-omega-institute/trureturing/issues/39093)

## Triage

The order inequality holds uniformly. Example 6.9(b) of the paper attains it along orders of the form 6k + 2, establishing sharpness on that family. The proof uses the deficit inequality for arbitrary integer diagonals with the stated boundary conditions. A characterization of the equality cases is open here.

## ASSUMED-UNVERIFIED

Historical priority and complete coverage of later references remain unverified.
