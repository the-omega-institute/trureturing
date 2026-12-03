---
slug: caro-petrusevski-skrekovski-tuza-grid-conjecture-28
bibkey: caro2025oddindependencegrids
doi: null
url: https://arxiv.org/abs/2510.01897v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/OddIndependence/OddGridConjecture28.result
---

# The Odd-Independence Density of Integer Grids in High Dimension

## Problem

Caro, Petruševski, Škrekovski and Tuza, Part II, arXiv:2510.01897v1, §6.1, Conjecture 28,
printed page 26, states:

> The odd independence density of the d-dimensional grid
> G_{d;∞} = P_∞ □ · · · □ P_∞ satisfies lim_{d→∞} ϱ_od(G_{d;∞}) = 1/3.

The paragraph before Proposition 13 on printed page 10 gives the density convention. For each
odd-independent set S and each n, take the supremum of the fraction of S in all translated
side-n boxes of ℤᵈ. Take the limsup as n tends to infinity and then the supremum over S.
The dimension limit ranges through every positive integer. [Primary source](https://arxiv.org/pdf/2510.01897v1)

## Motivation

Theorem 14 of Part II gives the lower bound 1/3 from a strong odd coloring with three colors.
The limiting behavior of the supremum over odd-independent sets is the subject of Conjecture 28.
The checked construction gives a different limit, 1/2.

## Gap

Part II v1 was posted on 2 October 2025. Part I was posted on 25 September 2025 and its v2,
posted on 16 February 2026, asks in Problem 40 whether the normalized odd independence number
of even-dimensional binary cubes tends to 1/2. The later Queen-graph paper studies adjacency
along entire rows, columns and diagonals. The pre-probe literature screen and the precise
claim are recorded in [issue #38163](https://github.com/the-omega-institute/trureturing/issues/38163).
[Part I v2, Problem 40](https://arxiv.org/html/2509.20763v2#ThmTheorem40) ·
[Queen graphs](https://arxiv.org/abs/2608.19024)

## Route

1. Choose r > 0 with q = 2ʳ ≤ 2d. In the binary 2d-cube, use each binary r-word as a coordinate
   label once and give all remaining coordinates the zero label. Select the even-parity words
   with nonzero label sum. Even vertices have zero selected neighbors. At odd vertices the
   selected-neighbor count is q − 1 at syndrome zero and 2d − 1 otherwise.
2. The parity and syndrome map is surjective and has equal fibers. Of 2q outputs, q − 1 are
   selected, so the selected cube fraction is 1/2 − 1/(2q).
3. The cyclic Gray map modulo four is bijective on each open neighborhood and on each
   translated side-four box. Pull back the cube set. Period tiling and an inner-and-outer
   box sandwich give uniform convergence across all lower corners. This supplies the lower
   bound under the exact order of supremum and limsup in the definition.
4. Pair adjacent vertices in one coordinate to obtain the upper bound 1/2. For a sharper
   estimate, k selected vertices of a side-n box send 2dk edges into its one-step enlargement.
   Every recipient is unselected and receives at most 2d − 1 such edges. Thus
   (4d − 1)k ≤ (2d − 1)(n + 2)ᵈ. At fixed d the boundary factor tends to one.
5. With q the largest power of two at most 2d, d < q ≤ 2d. The lower bound tends to 1/2 and
   the pairing bound holds in every positive dimension. Uniqueness of the real limit yields
   the literal negation of the 1/3 assertion.

## Falsifier

A failure would require a defect in the cube construction or its transfer, or a sequence of
dimensions tending to infinity on which the grid densities stay a positive distance from 1/2.
The uniform bounds rule out such a sequence.

## Evidence

The Lean endpoint is `D5/S3/Combinatorics/OddIndependence/OddGridConjecture28.result`.
The same module includes `density_bounds` and `corrected_limit`. The general even-cube
supplier is `D5/S3/Combinatorics/OddIndependence/OddCubeSyndrome.exists_oddIndependent`.
The finite construction uses the extended Hamming-code parity-check pattern. Its use here
keeps the even words outside the zero-syndrome fiber.

## Triage

- Proved in Lean for each positive d: 1/2 − 1/(2q) ≤ ρ(d) ≤ (2d − 1)/(4d − 1), where q is the
  largest power of two at most 2d. The upper estimate is strictly below 1/2 at fixed d.
- Proved in Lean: the limit through positive dimensions is 1/2, refuting the stated conjecture.
  Theorem 14's lower bound remains valid. The finite-dimensional exact values in general
  remain outside this settlement.
- Paper deduction for Part I Problem 40: the finite supplier gives the same lower bound with q
  the largest power of two at most the even cube dimension. Pairing along one coordinate gives
  the matching limiting upper bound 1/2. This related cube limit has no separate Lean endpoint
  in this package.
- Part II Problem 29 concerns independent sets of finite square grids. Its affirmative answer
  supplies the planar density via the paper's reduction. [Problem 29 dossier](caro-petrusevski-skrekovski-tuza-grid-three-eighths.md)

## ASSUMED-UNVERIFIED

The scope of the literature screen is the records listed in the preregistration and the
versioned source checks above. Exact odd independence numbers of all even-dimensional cubes
and general finite or fixed-dimensional grids are outside the scope of the argument.
