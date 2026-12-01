# A DSC group with an infinite-order element

## Abstract

The infinite dihedral group is DSC and its unit rotation has infinite order.

**Theorem 1.1 (A DSC group can contain an element of infinite order).**

$$\exists G, \operatorname{DSC}\left(G\right) \land (\exists g \in G, \forall n \in \mathbb{N}, 0 < n \Rightarrow g^{n} \neq 1)$$

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/Dihedral/DscInfiniteOrder.exists_dsc_group_with_infinite_order_element` (`✓ std3`). ∎

*Resolves.* `Problems/barber-ruskuc-2026-dsc-infinite-order` (proved) by `D5/S3/FiniteGroups/Dihedral/DscInfiniteOrder.exists_dsc_group_with_infinite_order_element`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"barber-ruskuc-2026-dsc-infinite-order","declaration_gid":"D5/S3/FiniteGroups/Dihedral/DscInfiniteOrder.exists_dsc_group_with_infinite_order_element","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Callum Barber and Nik Ruškuc (2026). *Comparing Numbers of Diagonal Subsemigroups and Congruences for Semigroups*. DOI: [10.48550/arXiv.2602.17286](https://doi.org/10.48550/arXiv.2602.17286). URL: <https://arxiv.org/abs/2602.17286v2>.

*Commentary.*

G ranges over groups. DSC(G) means that every reflexive relation R on G compatible with multiplication is an equivalence relation. Compatibility means that R(x,y) and R(u,v) imply R(xu,yv) for all x,y,u,v in G. The relation is taken in the multiplication-only signature.

Suppose every element of a group is conjugate to its inverse. From R(x,y), multiply on the right by the diagonal pair for the inverse of y. The resulting pair has first entry xy⁻¹ and second entry 1. Diagonal conjugation replaces the first entry by its inverse yx⁻¹. Right multiplication by the diagonal pair for x gives R(y,x). For transitivity, multiply the pair (x,y), the diagonal pair for the inverse of y, and the pair (y,z) in that order.

Take the infinite dihedral group. The reflection indexed by zero conjugates each rotation to its inverse, and each reflection equals its own inverse. Mathlib's order formula at modulus zero gives infinite order for the unit rotation. The same group and the same rotation witness the two existential choices.

## References

- Truth anchor: `D5/S3/FiniteGroups/Dihedral/DscInfiniteOrder.exists_dsc_group_with_infinite_order_element`
