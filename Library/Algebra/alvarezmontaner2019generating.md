---
bibkey: alvarezmontaner2019generating
authors: Josep Àlvarez Montaner
year: 2019
title: "Generating functions associated to Frobenius algebras"
doi: 10.1016/j.laa.2019.08.008
url: https://arxiv.org/abs/1802.07096v2
claim: "Section 5 asks whether all eigenvalues of the twisted Veronese determining matrix U are distinct. Section 4.3 defines U by digit-sum coefficients, and Theorem 4.4 gives a complexity recurrence from its minimal polynomial."
strata_touched:
  - D5/S3/Quantum/Schatten/CompoundMatrices
license: citation-only
triage: anchor
---

# Àlvarez Montaner on the Veronese determining matrix

## Verified locator

*Linear Algebra and its Applications* 582 (2019), 310–326.
DOI 10.1016/j.laa.2019.08.008. The page references below use the author's
arXiv:1802.07096v2 manuscript. URL https://arxiv.org/abs/1802.07096v2.
[Journal article](https://doi.org/10.1016/j.laa.2019.08.008) ·
[Versioned manuscript](https://arxiv.org/abs/1802.07096v2)

- §4.3, p. 10, defines \(M_{p,m}(k)\) and the one-based determining matrix
  \(U\). Theorem 4.4 on pp. 10–12 relates its minimal polynomial to the
  complexity recurrence.
  [Definition and theorem](https://arxiv.org/pdf/1802.07096v2#page=10)
- Remark 4.5, p. 12, conjectures distinctness from numerical evidence.
  Example 4.6 on pp. 12–13 reports a complex pair for \(p=31,r=1,m=18\).
  Corollary 4.7 on p. 13 relates the Perron eigenvalue to complexity.
  [Remark and example](https://arxiv.org/pdf/1802.07096v2#page=12) ·
  [Example continued and corollary](https://arxiv.org/pdf/1802.07096v2#page=13)
- §5, p. 15, asks explicitly whether all eigenvalues of \(U\) are different.
  The two adjacent questions concern \(p\to\infty\) limits of Frobenius
  complexity eigenvalues.
  [Questions](https://arxiv.org/pdf/1802.07096v2#page=15)

## Source scope

For prime \(p\) and positive integers \(r,m\) with \(r+1<m\), use
\(1\le i,j\le m-r-1\). The entry \(U_{ij}\) is the coefficient of
\(z^{r(p-1)+pi-j}\) in \((1+z+\cdots+z^{p-1})^m\), with zero
outside the support. The palindromic equality on p. 10 has a trailing
“\(=0\)” in the manuscript. The coefficient definition gives
\(M_{p,m}(k)=M_{p,m}(m(p-1)-k)\) and endpoint coefficients \(1\).
The characteristic polynomial uses the entries as integers, with roots
taken over \(\mathbb C\). The candidate proof extends the coefficient
matrix to integer bases \(b\ge2\) and permits \(r=0\).
The proof and the exact root count for Example 4.6 are in the
[problem dossier](../../Problems/alvarez-montaner-veronese-determining-matrix.md).

## Prior work

- Enescu and Yao, *On the Frobenius complexity of determinantal rings*,
  derive the same prime-characteristic matrix and its use in the
  complexity sequence in Discussion 3.2 and Definition 3.3.
  Theorem 3.4 handles \(m=r+2\), where the matrix is scalar. Their
  Perron–Frobenius application in §3.2 concerns the dominant eigenvalue
  for entrywise positive \(U\).
  [Article](https://doi.org/10.1016/j.jpaa.2017.04.011) ·
  [Manuscript](https://arxiv.org/abs/1503.03164)
- Holte's carries matrix adds \(m-1\) independent uniform base-\(b\)
  digits and has eigenvalues \(1,b^{-1},\ldots,b^{-(m-2)}\), as recorded
  in Diaconis and Fulman, §1, (H1) and (H5). For incoming carry \(j-1\)
  and outgoing carry \(i-1\), let \(S\) be the sum of the \(m-1\) digits.
  The carry condition is \(b(i-1)\le S+j-1\le bi-1\), equivalent to
  \(0\le bi-j-S\le b-1\). Appending the unique digit \(bi-j-S\)
  identifies these transitions with the coefficient \(c_{bi-j}\) of
  \((1+z+\cdots+z^{b-1})^m\). Thus the row-stochastic carries matrix is
  \(b^{-(m-1)}C^{\mathsf T}\) for the dossier's full matrix \(C\).
  The quoted carries eigenvalues give the powers of \(b\) for \(C\).
  [Holte](https://doi.org/10.1080/00029890.1997.11990612) ·
  [Diaconis–Fulman, §1](https://arxiv.org/pdf/0806.3583#page=1)
- Brenti and Welker, *The Veronese construction for formal power series
  and graded algebras*, Theorem 1.1 and Lemma 2.1, give the same
  coefficient decimation and diagonalize the matrix on indices
  \(0,\ldots,m\) in the dossier's notation. The columns with indices
  \(1,\ldots,m-1\) have zero entries in rows \(0\) and \(m\), so these
  indices support an invariant coordinate subspace for numerator
  coefficients. The restriction to that subspace is \(C\).
  The block with indices \(r+1,\ldots,m-1\) needs its own argument.
  [Article](https://doi.org/10.1016/j.aam.2009.01.001) ·
  [Theorem 1.1 and Lemma 2.1](https://arxiv.org/abs/0712.2645)
- The knot-deletion argument is the divided-difference form of spline
  knot refinement. Classical oscillation theory gives the positive
  simple spectrum criterion for a nonsingular totally nonnegative
  matrix with positive adjacent off-diagonal entries. The dossier
  verifies the required minors for this exact block and derives the
  spectral conclusion through the compounds.
  [de Boor, knot insertion](https://doi.org/10.1007/978-1-4612-6333-3_11) ·
  [Pinkus, Totally Positive Matrices](https://doi.org/10.1017/CBO9780511691713)

These references establish the defining recurrence, full-matrix spectra
and general matrix tools within their stated scopes. The literature
comparison leaves priority for the trailing-block inference undetermined.
