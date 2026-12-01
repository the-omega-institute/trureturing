---
slug: mandal-manna-dq-quotient-determinant
bibkey: mannamandaltura2026cographdqdeterminant
doi: null
url: https://arxiv.org/html/2611.06981v1#S14.Thmtheorem6
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/SpectralGraph/MandalMannaDQDilworthRefutation.cGraph
---

# The distance signless Laplacian quotient determinant of a C-graph

## Problem

Manna, Mandal and Tura ask to “give a closed form for det(xI − Q_{D^Q})”
in the determinant clause of Open Problem 14.6 of their survey. The matrix
is the equitable quotient of the distance signless Laplacian of a connected
C-graph with positive integer block sizes and even block count m ≥ 2.
Mandal and Manna give its entries in Theorem 4.3 and leave the determinant
expansion open in §4.4. [Survey question](https://arxiv.org/html/2611.06981v1#S14.Thmtheorem6) ·
[Source quotient](https://arxiv.org/html/2610.08599v1#S4.Thmtheorem3) ·
[Original gap](https://arxiv.org/html/2610.08599v1#S4.SS4)

## Motivation

The source factors the full characteristic polynomial into the local block
eigenvalue factors and the quotient determinant. An explicit quotient factor
therefore completes this characteristic polynomial in the block sizes.

## Gap

The quotient's off-diagonal entries carry column weights from the block
sizes. The ordinary Laplacian and adjacency matrix treatments give
related formulas. [Ordinary Laplacian](https://arxiv.org/html/2610.08599v1#S3) ·
[Adjacency matrix](https://arxiv.org/html/2212.07319v3#S4)

## Route

Use one-based indices. Set cᵢ to 1 for odd i and 2 for even i, and write
rᵢ = 3 − cᵢ. For block sizes αᵢ and transmissions Tᵢ, the quotient Q
has diagonal Tᵢ + (αᵢ − 1)cᵢ and off-diagonal αⱼ rₘₐₓ₍ᵢ,ⱼ₎.
Scaling column j of xI − Q by 1/αⱼ gives a symmetric matrix with
diagonal bᵢ = (x − Tᵢ + cᵢ)/αᵢ − cᵢ and off-diagonal −rₘₐₓ₍ᵢ,ⱼ₎.

Apply consecutive row and column differences, retaining the final row
and column. The adjacent-difference matrix is unit upper triangular.
Its congruence gives a tridiagonal matrix with diagonal
dᵢ = bᵢ + bᵢ₊₁ + 2rᵢ₊₁ for i < m and dₘ = bₘ. Both adjacent
off-diagonals are sᵢ = −bᵢ₊₁ − rᵢ₊₁.

Let W be the sum over matchings of the path on vertices 1,…,m.
Each matching contributes the product of −sᵢ² for its edges (i,i+1)
and dⱼ for its uncovered vertices. The recurrence
K₀ = 1, K₁ = d₁, Kᵢ = dᵢKᵢ₋₁ − sᵢ₋₁²Kᵢ₋₂ follows by conditioning
on the last vertex. The tridiagonal determinant obeys the same recurrence.
Thus det(xI − Q) = (∏ᵢ αᵢ)W = (∏ᵢ αᵢ)Kₘ.

## Falsifier

For a positive integer block vector of even length at least two, unequal
polynomials for the quotient determinant and scaled matching sum or
continuant would falsify the identity.

## Evidence

The theorem `D5/S3/Combinatorics/SpectralGraph/MandalMannaDQQuotientDeterminant.result`
gives the simultaneous identities with the actual block transmissions.
The polynomial for C(2,3) is x² − 15x + 44. For C(4,3,2,2), the
determinant is x⁴ − 64x³ + 1441x² − 13790x + 47808. [Source Example 4.4](https://arxiv.org/html/2610.08599v1#S4.Thmtheorem3)

## Triage

- **Proved.** The two explicit formulas agree with the source quotient
  determinant for the complete domain of the determinant clause.
- **Proved.** The scaling and matching identity also hold for arbitrary
  rational transmissions with positive block sizes.
- **Refuted.** The multiplicity clause asks for a decision on Conjecture
  10.10, the source paper's Conjecture 5.5. The frozen theorem
  `D5/S3/Combinatorics/SpectralGraph/MandalMannaDQDilworthRefutation.result`
  gives an eight-block counterexample. [Existing refutation](./mandal-manna-dq-dilworth.md)

## ASSUMED-UNVERIFIED

Publication priority beyond the checked original paper, survey and related
literature remains unverified.
