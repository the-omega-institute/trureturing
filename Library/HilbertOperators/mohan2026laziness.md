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

The nineteen-vertex witness in the accompanying D5 module has fourteen twins joined to two adjacent centres, with a five-vertex local attachment. Its full integer Laplacian has one rank-13 repeated eigenspace and six simple eigenvalues. The exact trace is
47862967811734962/2972595206392903.
The comparison graph DS(16,1) has one rank-15 repeated eigenspace and four simple eigenvalues, with trace
6685885/415568.
Their difference is
44011374218449901/3421926439696082864 > 0.
