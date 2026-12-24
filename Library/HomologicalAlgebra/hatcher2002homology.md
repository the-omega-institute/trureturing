---
bibkey: hatcher2002homology
authors: Allen Hatcher
year: 2002
title: "Algebraic Topology, Chapter 2: Homology"
doi: null
url: https://pi.math.cornell.edu/~hatcher/AT/ATch2.pdf
claim: "Degree-zero homology is a direct sum of one copy of the coefficients for each path-component, a zero-chain bounds exactly when its coefficients sum to zero on each component, and the reduced homology of a sphere is concentrated in the top degree."
strata_touched:
  - D5/S3/HomologicalAlgebra/SurfaceFaceRemoval
license: citation-only
triage: anchor
---

# Degree-zero homology and the homology of spheres

Section 2.1, Proposition 2.6, splits homology over path-components. Proposition 2.7 identifies the degree-zero homology of a path-connected space with the coefficients through the sum of coefficients. Its proof joins every point to a base point by a path and uses the paths as a one-chain. Corollary 2.14 gives the reduced homology of a sphere.

The Lean module reads each edge of a cellulated closed surface as an edge between its two faces. The curl of an edge cochain is then the boundary of a one-chain on this dual graph, and the range theorem is the statement of Propositions 2.6 and 2.7 for a finite directed multigraph with coefficients in any additive commutative group. Exactness on the bipyramid is the vanishing of the first cohomology of a sphere, and its last clause is the top degree.

The source uses integral singular chains. The Lean module works directly with finite functions, constructs the transporting cochains and the potential on the bipyramid explicitly, and treats an arbitrary set of removed faces. The cited statements are classical and no priority is claimed for them.

The whole book has its own note, [Algebraic Topology](../Geometry/hatcher2002algebraic.md).

## Verified locator

- URL: https://pi.math.cornell.edu/~hatcher/AT/ATch2.pdf
- Locator: Propositions 2.6 and 2.7, printed p. 109 (chapter PDF page 13), with the proof of Proposition 2.7 continuing on printed p. 110.
- Locator: Corollary 2.14, printed p. 114 (chapter PDF page 18).
