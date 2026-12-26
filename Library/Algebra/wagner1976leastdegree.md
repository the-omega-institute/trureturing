---
bibkey: wagner1976leastdegree
authors: Ascher Wagner
year: 1976
title: The faithful linear representation of least degree of S_n and A_n over a field of characteristic 2
doi: 10.1007/bf01213989
url: https://doi.org/10.1007/bf01213989
claim: For m > 6 the symmetric group on m letters has a unique faithful representation of least degree over a field of characteristic two, of degree m - 1 for odd m and m - 2 for even m.
strata_touched:
  - D5/S3/LinearAlgebra/Matrix/CornerSteps/LabelRepresentation
license: citation-only
triage: anchor
---

## Verified locator

DOI: https://doi.org/10.1007/bf01213989

Mathematische Zeitschrift 151 (1976), 127-137. The bibliographic record was read from Crossref. The theorem was read in the form in which arXiv:2308.15593, Theorem 3.17, quotes it. The text of the original article was not read.

# The least faithful representation of a symmetric group in characteristic two

Wagner determines the least degree of a faithful linear representation of the symmetric group on $m$ letters over a field of characteristic two. For $m > 6$ there is exactly one faithful representation of least degree. Its degree is $m - 1$ for odd $m$ and $m - 2$ for even $m$.

For even $m$ this representation acts on the subsets of even size of the $m$ letters modulo complements, with the symmetric difference as addition. The number of common elements modulo two is an invariant alternating form on this space.

## Relation to the formal statements

`D5/S3/LinearAlgebra/Matrix/CornerSteps/LabelRepresentation` writes this representation for $m = n + 2$ letters and even $n$ in the basis of the subsets $\{0, k\}$ with $1 \le k \le n$. The Lean statements identify the images of the transpositions with the reductions modulo two of the corner steps, their transposes, the centre step and the permutation matrices. They also prove the invariance of the form, faithfulness for $n \ge 4$ and the comparison of the image with the special linear group. The least degree and the uniqueness are results of the article and are not formalized.
