---
bibkey: devillersparkinsonvanmaldeghem2012automorphisms
authors: Alice Devillers, James Parkinson, and Hendrik Van Maldeghem
year: 2012
title: "Automorphisms and opposition in twin buildings"
doi: null
url: https://arxiv.org/abs/1203.6172v1
claim: Every duality of a finite projective plane has an absolute point, and no automorphism of a finite irreducible thick spherical building of rank at least 3 maps every residue of one fixed type to an opposite one.
strata_touched:
  - D5/S3/Geometry/FiniteGeometry/SubspaceOrthocomplements
license: citation-only
triage: anchor
---

<!-- GID: D5/L/LieTheory/devillersparkinsonvanmaldeghem2012automorphisms -->
# Automorphisms of buildings and opposite residues

Alice Devillers, James Parkinson and Hendrik Van Maldeghem, *Automorphisms and
opposition in twin buildings*, arXiv:1203.6172v1.

## Verified locator

- https://arxiv.org/abs/1203.6172v1

The abstract, Theorems 1.2 and 5.1 and Proposition 5.4 were read. Theorem 1.2
concerns irreducible 2-spherical locally finite thick twin buildings of rank at
least 3 and automorphisms that exchange the two halves. Such an automorphism
cannot map every residue of one fixed type to an opposite residue. Theorem 5.1
is a stronger form. The abstract states that the results also hold for all finite
irreducible spherical buildings of rank at least 3. Proposition 5.4 states that
any duality of a finite projective plane has an absolute point.

## Relation to the Lean module

Let V have finite dimension d over a finite division ring. The flags of proper
nonzero subspaces form a thick irreducible building of type A_(d-1), whose rank is
d-1. An anti-automorphism of the subspace lattice is an automorphism of this
building. A one-dimensional subspace is opposite to a hyperplane exactly when it is
not contained in it. An anti-automorphism without self-orthogonal lines would
therefore map every residue of the type of lines to an opposite one. Theorem 1.2
excludes this for d at least 4, and Proposition 5.4 for d = 3. The Lean proof does
not use buildings.
