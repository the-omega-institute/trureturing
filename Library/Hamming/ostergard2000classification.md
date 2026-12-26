---
bibkey: ostergard2000classification
authors: Patric R. J. Östergård and William D. Weakley
year: 2000
title: "Classification of binary covering codes"
doi: null
url: https://users.aalto.fi/~pat/8-2-12.html
claim: "In particular, we here give a link to a file with all optimal binary codes of length 8, covering radius 2, and size 12."
strata_touched:
  - D5/S3/Combinatorics/Hamming/EightWordPuncturedCover
license: citation-only
triage: anchor
---

# Optimal binary covering codes of length 8 and radius 2

## Verified locator

URL: https://users.aalto.fi/~pat/8-2-12.html

The page is headed "Classification of binary covering codes" and cites
P. R. J. Östergård and W. D. Weakley, Classification of binary covering codes,
Journal of Combinatorial Designs 8 (2000), 391–401,
`doi:10.1002/1520-6610(2000)8:6<391::AID-JCD1>3.0.CO;2-R`. It states:

> In particular, we here give a link to a file with all optimal binary codes of length 8, covering radius 2, and size 12.

The linked file lists 277 such codes. Optimal means of least size, so the
minimum size `K(8,2)` of a binary code of length `8` and covering radius `2` is
`12`. The lower bound `K(8,2) ≥ 12` is due to U. Blass and S. Litsyn, "The
smallest covering code of length 8 and radius 2 has 12 words", Ars Combinatoria
52 (1999), 309–318.

## Use in the library

`EightWordPuncturedCover.result` proves in the kernel that no eight words of
`F_2^8` cover every point but one at Hamming radius `2`. The published value
implies it: eight such words together with the missing point would form a code
of length `8` and covering radius `2` with nine words, and `9 < 12`.
