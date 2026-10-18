---
bibkey: lalinsmyth2013unimodularity
authors: Matilde N. Lalín; Chris J. Smyth
year: 2013
title: "Unimodularity of zeros of self-inversive polynomials"
doi: 10.1007/s10474-012-0225-4
url: https://arxiv.org/abs/1201.0774v1
claim: "Theorem 1 places every zero of a strictly higher self-inversive completion of a closed-disk polynomial on the unit circle."
strata_touched:
  - D5/S3/Zeros/LeeYang/PhysicalPathBoundary
license: citation-only
triage: anchor
---

## Verified locator

DOI: https://doi.org/10.1007/s10474-012-0225-4

Source: https://arxiv.org/abs/1201.0774v1

## Completion theorem

Theorem 1, page 3 of the arXiv version, assumes that a nonzero complex polynomial
h of degree n has all its zeros in the closed unit disk. For d>n and a complex
number lambda of modulus one, every zero of
z^(d-n) h(z) + lambda h*(z) lies on the unit circle, where
h*(z)=z^n conjugate(h(1/conjugate(z))).

For a real polynomial p with nonzero constant coefficient and no zero in the
open unit disk, use h=p.reverse and lambda=1. The resulting completion is
p(z)+z^d p(1/z). A direct factor proof uses
|conjugate(z)-a|^2-|1-az|^2=(|a|^2-1)(1-|z|^2)
for every root a of p, followed by multiplication over the root multiset.
The condition d>degree p supplies the strict inequality inside the disk;
reciprocity excludes zeros outside it.

This is an established completion theorem. Its application to a physical
split-weight family requires a separate proof of the seed hypothesis and
an exact identification with that family's polynomial.
