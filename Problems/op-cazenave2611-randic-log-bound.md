---
slug: op-cazenave2611-randic-log-bound
bibkey: cazenave2026spectralgraphconjecturesv2
doi: null
url: https://arxiv.org/html/2611.03879v2#S2.T1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/SpectralGraph/CazenaveRandicSpectralBound.result
---

# Cazenave's logarithmic Randić bound

## Problem

Tristan Cazenave, arXiv:2611.03879v2, [Table 1, p. 4, row 29](https://arxiv.org/pdf/2611.03879v2#page=4), companion entry 708250, proposes

$$
\lambda_2 \le \max_v \left(R+\log\frac{d_v}{N-d_v}\right)
$$

for every finite simple undirected connected graph of order N ≥ 2.

### Statement echo

| Source | Lean |
| --- | --- |
| All orders N ≥ 2 | Every natural n, vertex type `Fin (n+2)` |
| Simple undirected connected graph | `G : SimpleGraph (Fin (n+2))`, `G.Connected` |
| Second adjacency eigenvalue, multiplicity counted | `CazenaveRandicSpectralBound.adjEig G 1` |
| Unordered edge Randić sum | `CazenaveRandicSpectralBound.randic G` |
| Vertex score | `score G v` |
| Maximum | `(Finset.univ.image (score G)).max' (Finset.univ_nonempty.image _)` |
| Inequality | `result` proves λ₂ + H/(8Δ³) + (Δ−1)/(2Δ) strictly below the maximum score, with H = `edgeSpread G` and Δ = `G.maxDegree` |

[Source note](../Library/LinearAlgebra/cazenave2026spectralgraphconjecturesv2.md) · [Issue #45691](https://github.com/the-omega-institute/trureturing/issues/45691)

## Motivation

The Randić index and largest adjacency eigenvalue bound edge count. The negative square-energy lower bound leaves a positive margin when comparing the second adjacency eigenvalue to the Randić index.

## Gap

The author archive labels 708250 open. The bounded literature screen identified the established negative square-energy theorem and the Favaron–Mahéo–Saclé inequality. Related Cazenave rows and issue records concern distinct statements.

## Route

Write ρ = λ₁, t = max(λ₂,0), and Δ = max degree. The square-root degree test vector proves m ≤ ρR. The trace identity, sign partition and negative-energy bound give ρ²+t²+N−1 ≤ 2m. The negative-energy bound uses the supported DNN nonedge fold of the adjacency positive spectral part.

For each oriented edge uv, a_uv = √(d_u d_v). The residual a_uv/ρ + ρ/a_uv − 2 is nonnegative, and its total over oriented edges is bounded by 2(ρR−m). Extracting each edge from that sum gives (a_uv−ρ)² ≤ 2ρΔ(ρR−m). If H is the maximum of zero and (a_uv−a_wz)² over pairs of actual edges, the two-edge square estimate gives H ≤ 8ρΔ(ρR−m).

Completing the square gives (N−1)/(2Δ) + H/(8Δ³) ≤ R−λ₂. Since 1 ≤ Δ < N, log((N−Δ)/Δ) < (N−Δ)/(2Δ). A maximum-degree vertex attains the maximum because the score is increasing in degree. Subtracting the log from the gap shows that λ₂ + H/(8Δ³) + (Δ−1)/(2Δ) is strictly below the maximum score. Both corrections are nonnegative, which yields row 29.

## Falsifier

A connected simple graph of order at least two whose second adjacency eigenvalue exceeds the maximum score would falsify the proposed bound.

## Evidence

The source-bound result compiles with the three standard axioms propext, Classical.choice and Quot.sound. The two nonnegative corrections yield the original strict conclusion and its weak form by transitivity. The canonical source preserves multiplicity and the unweighted simple graph domain.

[Lean](../D5/S3/Combinatorics/SpectralGraph/CazenaveRandicLogBound.lean) · [Scribe](../Blueprint/D5/S3/Combinatorics/SpectralGraph/CazenaveRandicLogBound.scribe.cs)

## Triage

The proof establishes the strengthened strict bound and the quantitative margin. The degree correction is positive for Δ > 1 and vanishes at Δ = 1. The spread correction is positive when two edges have different degree products. In particular, paths on at least five vertices have edge degree products 2 and 4, giving a positive correction. The global optimum of the correction coefficient remains open.

## ASSUMED-UNVERIFIED

The author archive marks row 29 open. The inspected literature supplies the Favaron–Mahéo–Saclé and Liu–Tang–Zhang inputs, and Cazenave v2 records Maskrey’s distinct uniform gap bound. A bounded literature search did not identify a previous settlement of row 29 or the exact spread estimate. Worldwide priority and exhaustive literature absence remain unverified.
