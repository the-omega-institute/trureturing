---
bibkey: gantmacher1959skewrank
authors: F. R. Gantmacher
year: 1959
title: The Theory of Matrices, Volume II
doi: null
url: https://webhomes.maths.ed.ac.uk/~v1ranick/papers/gantmacher1.pdf#page=205
claim: An odd-order skew-symmetric matrix is singular, and the rank of a skew-symmetric matrix is even.
strata_touched:
  - D5/S3/LinearAlgebra/Matrix/RealSkewSpectralBounds
license: citation-only
triage: anchor
---

## Verified locator

Source: https://webhomes.maths.ed.ac.uk/~v1ranick/papers/gantmacher1.pdf#page=205

Volume II, chapter XI, §4, theorem 6, printed pp. 12–13. Theorem 6 gives even rank. Its proof uses odd-order singularity on the preceding page of the spread, and footnote 10 records it again. The real case follows because the rank and determinant of a real matrix agree with those after scalar extension to the complex numbers.

The Lean proof obtains even rank from the quotient by the radical and then uses rank-nullity to deduce odd-order singularity. The numerical trace and Schur-defect bounds use additional hypotheses specified by their own declarations.
