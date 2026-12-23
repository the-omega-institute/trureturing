---
bibkey: usmani1994inversion
authors: Riaz A. Usmani
year: 1994
title: Inversion of a Tridiagonal Jacobi Matrix
doi: 10.1016/0024-3795(94)90414-6
url: https://www.sciencedirect.com/science/article/pii/0024379594904146
claim: For a nonsingular tridiagonal matrix, the inverse entries are quotients of signed products of off-diagonal entries and principal minors by its determinant.
strata_touched:
  - D5/S3/Quantum/Information/GramGeometry/WeightedCycleGram.inverse_entries
license: citation-only
triage: anchor
---

# Endpoint entries of a tridiagonal inverse

The theorem on p. 413 uses the leading and trailing principal-minor
recurrences for the inverse of a nonsingular tridiagonal matrix. Set its
matrix order to \(n-2\) and its upper and lower off-diagonals to the same
positive path weights. If the determinant \(D\) is nonzero, the two endpoint
diagonal inverse entries are \(R/D\) and \(L/D\), with \(R\) the trailing and
\(L\) the leading principal minor of order \(n-3\). The upper endpoint
entry is \((-1)^{n-1}C/D\), with \(C\) the off-diagonal product. The Lean
identities at \(D=0\) follow from Mathlib's totalized inverse and division.

## Verified locator

[Journal DOI 10.1016/0024-3795(94)90414-6](https://doi.org/10.1016/0024-3795(94)90414-6)
· [Publisher record](https://www.sciencedirect.com/science/article/pii/0024379594904146)
· [Inverse-entry theorem, p. 413](https://www.sciencedirect.com/science/article/pii/0024379594904146/pdf#page=1)
