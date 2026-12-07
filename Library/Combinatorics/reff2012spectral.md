---
bibkey: reff2012spectral
authors: Nathan Reff
year: 2012
title: Spectral Properties of Complex Unit Gain Graphs
doi: 10.1016/j.laa.2011.10.021
url: https://arxiv.org/abs/1110.4554v2
claim: Theorem 5.1 gives the adjacency spectrum of a complex unit gain cycle in terms of its oriented gain product.
strata_touched:
  - D5/S3/Quantum/Information/GramGeometry/FourStateCycleGram
license: citation-only
triage: anchor
---

# The spectrum of a unit gain cycle

Theorem 5.1, equation (5.1) in arXiv:1110.4554v2, gives the adjacency
eigenvalues of an \(n\)-cycle with oriented gain product \(e^{i\theta}\)
as \(2\cos((\theta+2\pi j)/n)\) for \(0\le j<n\). The journal article
appears in *Linear Algebra and its Applications* 436, 3165–3176.

For the four-cycle, the paired vertex order places the gains on
\(0\to2\to1\to3\to0\), with gain \(e^{i\theta}\) on the closing edge
and gain \(1\) on the first three edges. If \(A\) is the gain adjacency
matrix, the Gram matrix at common positive overlap modulus \(r\) is
\(I+rA\). Its smallest eigenvalue is
\(1-2r\max(|\cos(\theta/4)|,|\sin(\theta/4)|)\).
Nonnegativity gives \(r^2(2+2|\cos(\theta/2)|)\le1\), or equivalently
\(r^2(2+|1+e^{i\theta}|)\le1\). These are the spectral antecedents of
the two equal-modulus semidefinite criteria. The Lean module derives
them by a Schur complement and allows any real common edge parameter.
