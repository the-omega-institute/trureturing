---
bibkey: adamaszek2012cyclepowers
authors: Michał Adamaszek
year: 2012
title: Splittings of independence complexes and the powers of cycles
doi: 10.1016/j.jcta.2012.01.009
url: https://arxiv.org/abs/1106.6250v4
claim: Section 1 records the classical homotopy types of independence complexes of paths and cycles.
strata_touched:
  - D5/S3/Geometry/FiniteGraphVertexSubstitution
  - D5/S3/Geometry/FiniteForestIndependence
  - D5/S1/Dynamics/Shadowing/CompactObservationSubshift
license: citation-only
triage: anchor
---

## Classical homotopy types

Adamaszek’s introduction cites Kozlov’s formulas for cycles and paths.
For cycle length $n=3k+1$ the independence complex has the homotopy
type of $S^{k-1}$, and for $n=3k+2$ it has the homotopy type of $S^k$.
Paths of lengths $3k$, $3k+1$, and $3k+2$ have types $S^{k-1}$,
contractible, and $S^k$, respectively, with empty path handled separately.

## Dihedral Fourier model

For $n\ge 2$ coprime to three, view the independence complex of the
cycle as probability profiles supported on independent sets. Projecting
onto the real Fourier subspace with frequencies $n/3<j<2n/3$ and
normalizing gives a dihedral-equivariant homotopy equivalence to its
unit sphere. A trigonometric zero count proves that the projection
never vanishes. A sign certificate for every adjacent pair gives an
equivariant section from the boundary of the convex hull of the projected
coordinate vectors. Rotation fixed spaces reduce to smaller cycles and
reflection fixed spaces reduce to paths. The classical homotopy formulas
and the equivariant Whitehead theorem then apply to the projection.
[Project proof and formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/992#issuecomment-7297943978)

For a finite cyclic system, a height-two marker gives an equivariant
probability profile supported on independent sets, and any such profile
gives a marker by taking the positive set of its zeroth coordinate.
On the dyadic sphere product, markers descend to a finite prefix.
The Fourier sphere excludes height-two markers in the first three
prefixes. The all-prefix obstruction in Shi’s finite dynamical-dimension
gap question and Lean verification remain open.
[Shi’s question](https://arxiv.org/pdf/2607.27880v1#page=17)
