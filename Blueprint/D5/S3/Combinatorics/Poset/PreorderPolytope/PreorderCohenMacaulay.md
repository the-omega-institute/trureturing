# Cohen–Macaulayness of preorder lattice-point posets

## Abstract

Prove Cohen–Macaulayness of preorder lattice-point posets.

**Definition 1.1 (The Cohen–Macaulay assertion in Question 4.6).**

Lean statement: `D5/S3/Combinatorics/Poset/PreorderPolytope/PreorderCohenMacaulay.claim`

*Formalization.* `D5/S3/Combinatorics/Poset/PreorderPolytope/PreorderCohenMacaulay.claim` (`✓ std3`).

*Citation.* Christos A. Athanasiadis and Frédéric Chapoton (2026). *Polytopes and posets associated to preorders*. DOI: [10.48550/arXiv.2605.26916](https://doi.org/10.48550/arXiv.2605.26916). URL: <https://arxiv.org/abs/2605.26916v1>.

*Commentary.*

Take a nonempty finite preordered set. Its lattice points are the nonnegative integer vectors whose sum on each lower ideal is at most the cardinality of that ideal. Order the points coordinatewise. In the link of each chain, including the empty chain, every augmented cycle below the top dimension is a boundary over the integers and every field.

**Theorem 1.2 (Vanishing of reduced homology in every link).**

Lean statement: `D5/S3/Combinatorics/Poset/PreorderPolytope/PreorderCohenMacaulay.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Poset/PreorderPolytope/PreorderCohenMacaulay.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Christos A. Athanasiadis and Frédéric Chapoton (2026). *Polytopes and posets associated to preorders*. DOI: [10.48550/arXiv.2605.26916](https://doi.org/10.48550/arXiv.2605.26916). URL: <https://arxiv.org/abs/2605.26916v1>.

*Commentary.*

Restrict the shelling to facets that contain the chosen chain. Deleting the chain from those facets gives a pure shelling of its link.

The new faces at each step contain the restriction face inside the current facet. If a cycle has a nonzero coefficient on a new face below top dimension, there is a vertex of the current facet outside the restriction face. Inserting that vertex with the incidence sign fills the cycle on the new faces. Subtracting this boundary leaves a cycle supported on earlier facets.

The incidence sign counts the vertices that precede the deleted vertex in its chain. This is the sign used by the augmented simplicial boundary.

## References

- Truth anchor: `D5/S3/Combinatorics/Poset/PreorderPolytope/PreorderCohenMacaulay.claim`
- Truth anchor: `D5/S3/Combinatorics/Poset/PreorderPolytope/PreorderCohenMacaulay.result`
- Dependency: [D5/S3/Combinatorics/Poset/PreorderPolytope/PreorderShelling](PreorderShelling.md)
