---
bibkey: guptaferguson2026additiveenergy
authors: Vishal Gupta, Sam Ferguson, Alex Iosevich, Joshua Iosevich, Haoyuan Tian, Ben Song
year: 2026
title: Additive energy and Fourier complexity of graphs
doi: 10.48550/arXiv.2610.31807
url: https://arxiv.org/abs/2610.31807v1
claim: "Question 12.1 asks for a structural classification of sharp cyclic labelings, including powers of two and orders with several distinct prime divisors."
strata_touched:
  - D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Classification
  - D5/S3/Combinatorics/Graph/Fourier/GuptaSharpOddSemiprime
license: citation-only
triage: anchor
---

## Verified locator

DOI: 10.48550/arXiv.2610.31807

Source: https://arxiv.org/abs/2610.31807v1

## Source correspondence

The authors call a fixed cyclic labeling sharp when its Fourier ratio attains the graph-energy lower bound (Definition 3.12). Theorem 3.15 identifies sharpness with the spectral additive-energy equality
$$
E_{\mathrm{edge}}(G,\pi)=N^2\operatorname{tr}(A^4).
$$

Here the labels of the ordered endpoints of an edge form an element of `ZMod N × ZMod N`. Both orientations of each undirected edge enter the additive energy. For a prescribed sum, a pair of directed edges is counted once for each admissible first edge, since the second is determined by that sum. The energy is the sum over all prescribed sums of the squares of these counts. Theorem 3.15 also gives an upper bound by the cube of twice the number of edges.

Theorem 4.1 uses the positive normalized characters and represents the adjacency in that basis by a Hermitian matrix with at most one nonzero entry per column. Zero columns are allowed. With the negative-exponent unitary Fourier matrix `F`, this matrix is `FAF*`. The matrix of the two-dimensional Fourier transform in the paper is `FAF`. The column permutation given by negating the column-frequency index takes one to the other.

Question 12.1 asks for a structural description in place of the entrywise Boolean constraints of Section 4. The power-of-two case uses the two parity classes and the paired frequencies above each half-frequency. For distinct odd primes the source normal form and Proposition 4.5 reduce the support to CRT unit orbits. Proposition 4.7 supplies the twisted-difference construction, and Example 4.8 uses it at order 15. The Lean odd semiprime theorem establishes the converse uniformly in the two primes and the fixed labeling.

[Definition 3.12](https://arxiv.org/html/2610.31807v1#S3.Thmtheorem12) · [Theorem 3.15](https://arxiv.org/html/2610.31807v1#S3.Thmtheorem15) · [Theorem 4.1](https://arxiv.org/html/2610.31807v1#S4.Thmtheorem1) · [Proposition 4.5](https://arxiv.org/html/2610.31807v1#S4.Thmtheorem5) · [Theorem 4.6](https://arxiv.org/html/2610.31807v1#S4.Thmtheorem6) · [Proposition 4.7](https://arxiv.org/html/2610.31807v1#S4.Thmtheorem7) · [Example 4.8](https://arxiv.org/html/2610.31807v1#S4.Thmtheorem8) · [Question 12.1](https://arxiv.org/html/2610.31807v1#S12.Thmtheorem1)
