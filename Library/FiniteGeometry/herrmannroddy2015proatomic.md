---
bibkey: herrmannroddy2015proatomic
authors: Christian Herrmann and Michael S. Roddy
year: 2015
title: "Proatomic modular ortholattices: Representation and equational theory"
doi: null
url: https://arxiv.org/abs/1501.02477v1
claim: Theorem 2.10 states that every finite modular ortholattice is a direct product of Boolean algebras and lattices MO_n.
strata_touched:
  - D5/S3/Geometry/FiniteGeometry/SubspaceOrthocomplements
license: citation-only
triage: anchor
---

<!-- GID: D5/L/FiniteGeometry/herrmannroddy2015proatomic -->
# Finite modular ortholattices

Christian Herrmann and Michael S. Roddy, *Proatomic modular ortholattices:
Representation and equational theory*, arXiv:1501.02477v1.

## Verified locator

- https://arxiv.org/abs/1501.02477v1

Theorem 2.10 was read. The authors present it as a formulation of results of
R. Baer, *Polarities in finite projective planes* (1946), and of G. Birkhoff and
J. von Neumann, *The logic of quantum mechanics*, Annals of Mathematics 37 (1936),
823-843. Those two texts were not read here.

## Relation to the Lean module

The lattice of subspaces of a finite vector space of dimension at least two is
modular and directly indecomposable. If it has an orthocomplement, the theorem
makes it a lattice MO_n, which has height two and 2n atoms. The dimension is then
two and the number |K|+1 of lines is even. The converse pairs off the lines. The
Lean proof does not use the theorem, and it also covers infinite dimension.
