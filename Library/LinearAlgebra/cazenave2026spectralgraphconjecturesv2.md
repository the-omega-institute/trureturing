---
bibkey: cazenave2026spectralgraphconjecturesv2
authors: Tristan Cazenave
year: 2026
title: Lemmas and Conjectures in Spectral Graph Theory
doi: null
url: https://arxiv.org/html/2611.03879v2#S2.T1
claim: "Table 1 row 29 gives a logarithmic Randić bound on the second adjacency eigenvalue; rows 38 and 39 give Laplacian rank and Randić index bounds involving radius."
strata_touched:
  - D5/S3/Combinatorics/SpectralGraph/CazenaveLaplacianRankRadiusRefutation
  - D5/S3/Combinatorics/SpectralGraph/CazenaveRandicRadiusRefutation
  - D5/S3/Combinatorics/SpectralGraph/CazenaveRandicLogBound
license: citation-only
triage: anchor
---

# Cazenave’s radius inequalities in arXiv v2

## Verified locator

[Table 1, arXiv v2](https://arxiv.org/html/2611.03879v2#S2.T1) · [Row 38](https://arxiv.org/html/2611.03879v2#S2.T1.4.39) · [Row 39](https://arxiv.org/html/2611.03879v2#S2.T1.4.40)

## Radius inequalities in arXiv v2

Table 1 gives the following two rows on the domain in Section 1.

| Row | Companion identifier in #43319 | Inequality |
| --- | --- | --- |
| 38 | 2547129 | \(\operatorname{rk}(\mathcal L)\le \lambda_1^{2+\mathrm{rad}}\) |
| 39 | 1009909 | \(R\le \lambda_1^{1+\mathrm{rad}}\) |

Here \(\mathcal L=D-A\) is the ordinary Laplacian, \(\lambda_1\) is the
largest algebraic eigenvalue of the ordinary adjacency matrix, and
\(\mathrm{rad}\) is the minimum vertex eccentricity. The source's connectedness
and order bounds give a finite radius and at least one edge. Its Randić index
counts each edge once and weights it by the reciprocal square root of the
product of endpoint degrees. The two refutations use labels
\(\operatorname{Fin}(n+2)\) over all \(n\in\mathbb N\).

[Section 1, graph conventions](https://arxiv.org/html/2611.03879v2#S1) · [Table 1, rows 38 and 39](https://arxiv.org/html/2611.03879v2#S2.T1) · [Preregistration #43319](https://github.com/the-omega-institute/trureturing/issues/43319)


## Logarithmic Randić inequality

Table 1, p. 4, row 29 (companion identifier 708250) asserts
\(\lambda_2\le \max_v(R+\log(d_v/(N-d_v)))\). The eigenvalue is the
second largest algebraic occurrence and N is the graph order. Connectedness
and N ≥ 2 ensure 1 ≤ d_v ≤ N − 1. The proof uses the negative square-energy
bound and Favaron–Mahéo–Saclé, the latter stated as Theorem 2 in this version.
The formal result strengthens the weak source claim with a nonnegative correction depending on the spread of square roots of edge degree products.

[Row 29](https://arxiv.org/pdf/2611.03879v2#page=4) · [Issue #45691](https://github.com/the-omega-institute/trureturing/issues/45691)
