---
bibkey: ardilabeckmcwhirter2020coxeter
authors: Federico Ardila, Matthias Beck, Jodi McWhirter
year: 2020
title: "The Arithmetic of Coxeter Permutahedra"
doi: 10.48550/arXiv.2004.02952
url: https://arxiv.org/abs/2004.02952
claim: "Proposition 2.1 gives Stanley's lattice-point formula for an integral zonotope."
strata_touched:
  - D5/S3/Combinatorics/Lattices/RelativePhaseRecordCapacity
license: citation-only
triage: anchor
---

# Counting lattice points of an integer zonotope

## Verified locator

DOI: 10.48550/arXiv.2004.02952

URL: https://arxiv.org/abs/2004.02952

Locator: Section 2.2, Proposition 2.1, page 4 of the arXiv version.

Stanley's formula sums relative volumes over linearly independent subsets of the
integer generators, weighting by the dilation parameter raised to the subset size.
At dilation one, the generators of lengths a, b and c along (1,0), (0,1) and
(1,1) give singleton contributions a+b+c and pair contributions ab+ac+bc.
The empty subset contributes one. Zero lengths can be omitted.

The repository's finite model uses only integer indices on the three segments.
An integer point in their real Minkowski sum has an integer preimage by taking
the diagonal index to be the minimum of its two coordinates and c. This
identifies the finite image with the lattice points counted by the formula.
The Lean proof counts that image directly by a disjoint partition. The
[formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1391)
supplied this finite-image definition and its proof.
