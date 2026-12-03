---
slug: bartoli-borello-marino-2024-question-4-4
bibkey: bartoliborellomarino2024saturatinglinearsets
doi: 10.1016/j.ffa.2024.102390
url: https://arxiv.org/abs/2306.17081v2
triage: theorem
motivation_gids:
  - D5/S3/Geometry/FiniteGeometry/BartoliBorelloMarino44.result
---

# Bartoli–Borello–Marino Question 4.4

## Problem

Daniele Bartoli, Martino Borello and Giuseppe Marino ask in *Saturating linear sets of minimal rank*, arXiv:2306.17081v2, §4:

> Can we find examples of rank ρ-saturating sets in V(ρt, qᵐ) of minimal F_q-dimension non-equivalent to those in Theorem 2.1 and Remark 2.2?

[Question 4.4, p. 13](https://arxiv.org/pdf/2306.17081v2#page=13)

### Statement echo

| Source clause | Lean counterpart |
| --- | --- |
| V(ρt,qᵐ) | Take ρ=t=2 and m=5. The base field F has odd cardinality q and E has F-dimension 5. `Ambient E` is E⁴. |
| Rank ρ saturation | Every vector is an E-linear combination of at most two vectors of U, and some vector is outside every E-multiple of a vector of U. These are `CoversTwo` and `¬ CoversOne`. For a nonzero vector an expression with one or two nonzero summands gives the corresponding projective span. Zero is represented by zero coefficients. |
| Minimal F_q-dimension | U has F-dimension 7. Every F-subspace of E⁴ satisfying `CoversTwo` has F-dimension at least 7. |
| Non-equivalence | `projectivePoints` is the set of classes of nonzero vectors in a subspace. For every E-automorphism σ and every invertible σ-semilinear map T, the projective image of U fails to lie in the comparison point set. This rules out equality. |
| Theorem 2.1 and Remark 2.2 | The comparison subspaces are the graphs of x ↦ x^(qˢ) with two free F-coordinates. Theorem 2.1 uses s=1 and Remark 2.2 allows gcd(5,s)=1. The q-power Frobenius has period 5, so `Fin 4` with exponent index shifted by 1 covers every comparison. |

## Motivation

The source note is `D5/L/LinearAlgebra/bartoliborellomarino2024saturatinglinearsets`. The problem record specifies the difference graph and the Frobenius and projective rigidity arguments. [Issue #38142](https://github.com/the-omega-institute/trureturing/issues/38142)

## Gap

Theorem 2.1 gives the minimum rank. Question 4.4 asks for a second class at that rank. Lunardon–Polverino's scattered construction supplies related polynomial examples. The scoped literature screen in #38142 found no earlier settlement for the four-dimensional projective comparison here. [Issue #38142](https://github.com/the-omega-institute/trureturing/issues/38142) · [Lunardon–Polverino](https://doi.org/10.1023/A:1011265919847)

## Route

Take U to consist of the vectors (x, x^q−x^(q⁴), a, b), with x in E and a,b in F. The norm in the degree-five extension rules out distinct proportional graph vectors with scalar outside F. Two independently scaled copies of the graph then span E² over F. Choose their scalars to accommodate the last two coordinates. A ratio outside F in those coordinates excludes coverage by one point.

For any two-covering subspace of F-dimension d, independently rescale both coefficients by nonzero elements of F and shear one by a multiple of the other. The resulting injection gives q²⁰(q−1)²q ≤ q^(10+2d). If d≤6 and q≥3, this contradicts (q−1)²>q.

The first coordinate plane supplies at least q⁴ distinct projective points. A different E-plane meets either system in F-dimension at most 3. Any projective inclusion therefore preserves the first plane. Normalize the images of representatives with last two coordinates (1,1) using a common nonzero quotient coordinate, then subtract the image of the representative with first coordinates zero. This yields an injective E-linear map between the two graphs. The coefficient identity in the five Frobenius monomials forces the second column of the map to vanish for each of the four comparison powers. A field automorphism on all coordinates preserves the difference system, which reduces the semilinear case to the linear case.

## Falsifier

A subspace of dimension at most 6 covering E⁴ by two points, a vector outside the witness's two-point spans, or a semilinear projective inclusion in any of the four comparison point sets would contradict the corresponding clause.

## Evidence

The uniform result is `D5/S3/Geometry/FiniteGeometry/BartoliBorelloMarino44.result`. The difference-polynomial witness and proof were supplied by Nyx GPT Pro. [Issue #38142](https://github.com/the-omega-institute/trureturing/issues/38142)

## Triage

The theorem gives an affirmative answer for every odd base order in degree 5 with ρ=t=2. In particular, the extension of `ZMod 3` given by `GaloisField 3 5` witnesses the existential claim. The norm argument uses the distinction between 1 and −1. The characteristic-two case and other parameter choices are outside the theorem, and the theorem gives no classification of all minimum-rank systems.

## ASSUMED-UNVERIFIED

Exhaustive literature priority and correspondence with the journal text remain unverified. The statement follows the versioned arXiv PDF. [arXiv v2](https://arxiv.org/abs/2306.17081v2) · [Journal DOI](https://doi.org/10.1016/j.ffa.2024.102390)
