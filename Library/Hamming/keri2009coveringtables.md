---
bibkey: keri2009coveringtables
authors: Gerzson Kéri
year: 2009
title: "Tables for bounds on covering codes"
doi: null
url: https://old.sztaki.hu/~keri/codes/2_tables.pdf
claim: "Bounds on K(n, R), R = 1, 2, 3 (lower and upper bounds on the size of binary optimal covering codes): the row n = 5 lists 7 and the row n = 6 lists 12 for R = 1."
strata_touched:
  - D5/S3/ConceptDynamics/Sufficiency/OrthantLocalityValues
license: citation-only
triage: anchor
---

# Sizes of small binary covering codes

`K(n,R)` is the least number of binary words of length `n` such that every
binary word of length `n` lies within Hamming distance `R` of one of them.

## Verified locator

URL: https://old.sztaki.hu/~keri/codes/2_tables.pdf

The file is the table for binary codes on the page "Tables for bounds on
covering codes", https://old.sztaki.hu/~keri/codes/index.htm, in the version of
15 October 2009. Page 1, "Bounds on K(n, R), R = 1, 2, 3", lists `K(5,1) = 7`
with the key letter of Taussky–Todd (1948) for both bounds, and `K(6,1) = 12`
with the key letter of Stanton–Kalbfleisch, which stands for 1968 and 1969 in the
key to the lower bounds and for 1968 in the key to the upper bounds.
It also lists `K(8,2) = 12`, with the lower bound attributed to Blass–Litsyn
(1998 and 1999) and the upper bound to Cohen–Lobstein–Sloane (1986).

## Use in the library

`OrthantLocalityValues.delta_bounds` uses one code of length `5` with `7` words
and one code of length `6` with `12` words, both of covering radius `1`. The
module writes the codes out and proves, for every vector of odd integers, that
some code word has inner product at least `3`, respectively `4`, with it. The
optimality of the two sizes is not used.
