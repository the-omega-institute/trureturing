---
bibkey: mohan2026laziness
authors: Amulya Mohan; Christino Tamon; Yichi Xu; Hanmeng Zhan
year: 2026
title: "Laziness of Quantum Walks on Graphs"
doi: 10.48550/arXiv.2608.20739
url: https://arxiv.org/abs/2608.20739v1
claim: "Section 8(i) asks whether DS(n-3,1) maximizes the Laplacian average mixing trace over connected n-vertex graphs with connected complements."
license: citation-only
triage: anchor
strata_touched:
  - D5/S3/Quantum/Dynamics/LaplacianLazinessDoubleStarRefutation
---

# Mohan, Tamon, Xu and Zhan, Laplacian laziness

The source is arXiv:2608.20739v1, submitted 21 August 2026. Section 1
defines the Laplacian quantum walk with $L=D-A$ and the average mixing
matrix as the sum of Hadamard squares of the orthogonal projectors onto
the distinct eigenspaces of $L$. Laziness is the trace of that matrix.
Section 8(i) asks whether $DS(n-3,1)$ maximizes this trace over connected
graphs whose complements are connected.

The arXiv submission history listed only v1 on 2 December 2026. An
independent search covering 21 August through 2 December 2026 used OpenAlex
exact-title, citing-work and phrase queries and GitHub's native issue
search, which surfaced issue #13090. OpenAlex record W7204080673 listed
one citing work, W7223157046 (Kang, arXiv:2610.27498). Kang's maximum and
equality characterization concern adjacency-based walks and leave the
Laplacian question in Section 8(i) unresolved in that work. No competing
resolution was found in the material screened. The Semantic Scholar
lookup, arXiv API query and additional web searches were incomplete.
Worldwide priority remains unestablished.
[arXiv history](https://arxiv.org/abs/2608.20739) ·
[OpenAlex record](https://openalex.org/W7204080673) ·
[Kang](https://arxiv.org/abs/2610.27498) ·
[Issue #13090](https://github.com/the-omega-institute/trureturing/issues/13090)

The nineteen-vertex witness in the accompanying D5 module has fourteen
twins joined to two adjacent centres, with a five-vertex local attachment.
Ordinary exact spectral arithmetic gives one rank-13 eigenspace and six
simple eigenvalues for the witness, and one rank-15 eigenspace and four
simple eigenvalues for $DS(16,1)$.

Theorem 5.2 (PDF p. 15) gives the comparison trace 6685885/415568 for
$DS(16,1)$. The integer certificate independently reproduces that value
and gives the witness trace 47862967811734962/2972595206392903. The
difference 44011374218449901/3421926439696082864 > 0 gives a strict
counterexample to Section 8(i).

## Verified locator

DOI: https://doi.org/10.48550/arXiv.2608.20739

Source: https://arxiv.org/abs/2608.20739v1

Section 8(i) states the maximum question. Theorem 5.2 gives the
double-star comparison, and Theorem 6.25 establishes the non-star tree
maximum.
