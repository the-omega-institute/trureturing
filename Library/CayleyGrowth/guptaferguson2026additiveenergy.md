---
bibkey: guptaferguson2026additiveenergy
authors: Vishal Gupta, Sam Ferguson, Alex Iosevich, Joshua Iosevich, Haoyuan Tian, Ben Song
year: 2026
title: Additive energy and Fourier complexity of graphs
doi: 10.48550/arXiv.2610.31807
url: https://arxiv.org/abs/2610.31807v1
claim: "Question 12.1 asks for a structural classification of sharp cyclic labelings, including the case of graph orders that are powers of two."
strata_touched:
  - D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Classification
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

Theorem 4.1 uses the positive normalized characters and represents the adjacency in that basis by a Hermitian matrix with at most one nonzero entry per column. Its columns include those of isolated zero Fourier coefficients. With the negative-exponent unitary Fourier matrix `F`, this matrix is `FAF*`. The matrix of the two-dimensional Fourier transform in the paper is `FAF`. The column permutation given by negating the column-frequency index takes one to the other.

Question 12.1 asks for a structural description in place of the entrywise Boolean constraints of Section 4. The power-of-two case uses the two parity classes and the paired frequencies above each half-frequency. The question separately asks about orders with several distinct prime divisors.

[Definition 3.12](https://arxiv.org/html/2610.31807v1#S3.Thmtheorem12) · [Theorem 3.15](https://arxiv.org/html/2610.31807v1#S3.Thmtheorem15) · [Theorem 4.1](https://arxiv.org/html/2610.31807v1#S4.Thmtheorem1) · [Question 12.1](https://arxiv.org/html/2610.31807v1#S12.Thmtheorem1)
