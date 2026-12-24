# Tight components and odd cycles

## Abstract

The tight retained equations control the integrality of extreme heights.

**Theorem 1.1 (Alternation on positive tight components).**

Lean statement: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/TightHeights.no_signed_tight_component`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/TightHeights.no_signed_tight_component` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xinru Jiang, Shuai Yang, Yueming Zhong (2026). *Transfer Matrices and Ehrhart Theory for Path and Cyclic Block Polytopes*. DOI: [10.48550/arXiv.2607.22008](https://doi.org/10.48550/arXiv.2607.22008). URL: <https://arxiv.org/abs/2607.22008v1>.

*Commentary.*

Assign opposite signs across tight edges of selected components and zero off those components. If their heights are positive, the resulting nonzero direction preserves all active equalities and permits a small step in both directions.

**Theorem 1.2 (The odd-cycle obstruction).**

Lean statement: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/TightHeights.all_tight_odd_of_nonintegral`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/TightHeights.all_tight_odd_of_nonintegral` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xinru Jiang, Shuai Yang, Yueming Zhong (2026). *Transfer Matrices and Ehrhart Theory for Path and Cyclic Block Polytopes*. DOI: [10.48550/arXiv.2607.22008](https://doi.org/10.48550/arXiv.2607.22008). URL: <https://arxiv.org/abs/2607.22008v1>.

*Commentary.*

With integral bounds, tight edges connect heights of the same integral status. The nonintegral heights are positive and permit alternating signs whenever there is a missing tight edge or the cycle length is even.

**Theorem 1.3 (Feasible odd all-tight solution).**

Lean statement: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/TightHeights.all_tight_odd_extreme`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/TightHeights.all_tight_odd_extreme` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xinru Jiang, Shuai Yang, Yueming Zhong (2026). *Transfer Matrices and Ehrhart Theory for Path and Cyclic Block Polytopes*. DOI: [10.48550/arXiv.2607.22008](https://doi.org/10.48550/arXiv.2607.22008). URL: <https://arxiv.org/abs/2607.22008v1>.

*Commentary.*

An alternating direction around an odd cycle equals its own negative and hence vanishes. The feasible all-tight solution is an extreme height vector.

**Theorem 1.4 (Doubled heights and parity).**

Lean statement: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/TightHeights.all_tight_odd_parity`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/TightHeights.all_tight_odd_parity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xinru Jiang, Shuai Yang, Yueming Zhong (2026). *Transfer Matrices and Ehrhart Theory for Path and Cyclic Block Polytopes*. DOI: [10.48550/arXiv.2607.22008](https://doi.org/10.48550/arXiv.2607.22008). URL: <https://arxiv.org/abs/2607.22008v1>.

*Commentary.*

Modulo integers, successive heights are negatives of one another. An odd traversal makes twice each height integral. These doubled heights have the same parity and sum to the total capacity, so that total determines their parity.

## References

- Truth anchor: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/TightHeights.all_tight_odd_extreme`
- Truth anchor: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/TightHeights.all_tight_odd_of_nonintegral`
- Truth anchor: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/TightHeights.all_tight_odd_parity`
- Truth anchor: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/TightHeights.no_signed_tight_component`
- Dependency: [D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/VertexHeights](VertexHeights.md)
