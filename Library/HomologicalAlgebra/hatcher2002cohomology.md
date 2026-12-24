---
bibkey: hatcher2002cohomology
authors: Allen Hatcher
year: 2002
title: "Algebraic Topology, Chapter 3: Cohomology"
doi: null
url: https://pi.math.cornell.edu/~hatcher/AT/ATch3.pdf
claim: "A connected manifold is orientable exactly when its orientation double cover has two components. The top homology of a closed connected manifold with coefficients in a ring R is R when the manifold is R-orientable and otherwise the set of r with 2r = 0."
strata_touched:
  - D5/S3/HomologicalAlgebra/SignedSurfaceCohomology
license: citation-only
triage: anchor
---

# Orientation covers and top homology of closed manifolds

Section 3.3, Proposition 3.25, characterizes orientability of a connected manifold by the number of components of its orientation double cover. Theorem 3.26 computes the top homology of a closed connected manifold with coefficients in a commutative ring R with identity. It is R in the R-orientable case and is identified with the set of r in R with 2r = 0 otherwise.

The Lean module proves the counterparts for finite cell surfaces given by the two faces beside each edge and a sign. Signed faces and their chains play the role of the orientation double cover. Its second cohomology is one copy of the coefficients, or the coefficients modulo doubles, for each closed component. For a finite coefficient group the latter has as many elements as the group of x with 2x = 0 in Theorem 3.26.

The source uses manifolds and singular homology. The Lean module constructs edge cochains directly, allows any additive commutative group, several components and an arbitrary set of removed faces, and does not use the classification of surfaces or a duality theorem. The count of first cohomology combines the second cohomology with the Euler characteristic, as in Theorem 2.44 of the same book. The cited statements are classical and no priority is claimed for them.

Chapter 2 has its own note, [homology](hatcher2002homology.md).

## Verified locator

- URL: https://pi.math.cornell.edu/~hatcher/AT/ATch3.pdf
- Locator: Proposition 3.25, printed p. 234 (chapter PDF page 50).
- Locator: Theorem 3.26, printed p. 236 (chapter PDF page 52).
