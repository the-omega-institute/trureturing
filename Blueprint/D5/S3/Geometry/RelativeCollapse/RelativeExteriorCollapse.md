# Relative collapse by exterior apex toggles

## Abstract

Compatible apex choices on exterior faces give a relative elementary collapse.

**Theorem 1.1 (Apex toggles give a sequence to the retained subcomplex).**

Lean statement: `D5/S3/Geometry/RelativeCollapse/RelativeExteriorCollapse.exists_sequence`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/RelativeCollapse/RelativeExteriorCollapse.exists_sequence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let L be a subcomplex of K on a finite decidable vertex type. Assign an apex to each finite vertex set. For every face of K outside L, inserting its apex must give a face of K and erasing that apex must leave a nonempty face outside L. Comparable faces of K outside L must have the same apex.

Choose an inclusion-maximal exterior face missing its apex. Agreement on comparable exterior faces makes its apex insertion its sole strict coface. Deleting this free pair retains L and preserves apex insertion on the remaining exterior faces. Induction on the number of remaining faces gives a sequence from K to L.

## References

- Truth anchor: `D5/S3/Geometry/RelativeCollapse/RelativeExteriorCollapse.exists_sequence`
- Dependency: [D5/S3/Geometry/FiniteRelativeConeCollapse](../FiniteRelativeConeCollapse.md)
