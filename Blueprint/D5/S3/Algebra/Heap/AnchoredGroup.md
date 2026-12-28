# Heaps and their anchored groups

## Abstract

The laws of a ternary comparison operation are those of x y⁻¹ z in a group with a chosen unit, and changing the unit is an isomorphism.

A ternary operation T on a set satisfies the heap laws when T(x, x, z) = z, T(x, z, z) = x and T(T(x, y, z), u, v) = T(x, y, T(z, u, v)). For a base point o the group anchored at o has the product T(x, o, z), the unit o and the inverse T(o, x, o). It is written group(o), with product mul and inverse inv.

Equality in the statements is a relation that comes with the operation and that the laws make a congruence. Ordinary equality is one such relation, and equality of the represented rational point is another. The heap laws and the group laws include that the relation is a congruence for the operations.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (A heap is a group without its unit).**

$${(\forall o, \operatorname{HeapLaws}\left(T\right) \Leftrightarrow {(\exists G, \left(\operatorname{GroupLaws}\left(G\right) \land \operatorname{one}\left(G\right) = o\right) \land {(\forall x, y, z, \operatorname{T}\left(x, y, z\right) = \operatorname{heap}\left(G, x, y, z\right))})})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/Heap/AnchoredGroup.heap_laws_iff_group` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here heap(G, x, y, z) is the element x y⁻¹ z of the group G. The base point o is arbitrary, so any element can serve as the unit.

This is Omega.Heap.laws_iff_group.

**Theorem 1.2 (The group at a base point).**

$$\operatorname{HeapLaws}\left(T\right) \Rightarrow {(\forall o, \operatorname{GroupLaws}\left(\operatorname{group}\left(o\right)\right) \land {(\forall x, y, z, \operatorname{T}\left(x, y, z\right) = \operatorname{mul}\left(\operatorname{mul}\left(x, \operatorname{inv}\left(y\right)\right), z\right))})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/Heap/AnchoredGroup.anchored_group_laws` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The product and the inverse on the right are those of the group anchored at o. The left side does not mention o.

This is Omega.Heap.Laws.groupAt_laws together with Omega.Heap.Laws.tri_eq_mul_inv_mul.

**Theorem 1.3 (Changing the base point on the right).**

$$\operatorname{HeapLaws}\left(T\right) \Rightarrow {(\forall o, p, \operatorname{mutuallyInverseIsomorphisms}\left(\operatorname{right}\left(o, p\right), \operatorname{right}\left(p, o\right)\right) \land {(\forall q, x, \operatorname{T}\left(\operatorname{T}\left(x, o, p\right), p, q\right) = \operatorname{T}\left(x, o, q\right))})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/Heap/AnchoredGroup.right_change_isomorphism` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The map right(o, p) sends x to T(x, o, p). It is an isomorphism from the group at o to the group at p, and right(p, o) is its inverse. The second part says that two changes of base point compose to one.

This is Omega.Heap.Laws.baseChange_isIso together with Omega.Heap.Laws.baseChange_comp.

**Theorem 1.4 (Changing the base point on the left).**

$$\operatorname{HeapLaws}\left(T\right) \Rightarrow {(\forall o, p, \operatorname{mutuallyInverseIsomorphisms}\left(\operatorname{left}\left(o, p\right), \operatorname{left}\left(p, o\right)\right) \land {(\forall q, x, \operatorname{T}\left(q, p, \operatorname{T}\left(p, o, x\right)\right) = \operatorname{T}\left(q, o, x\right))})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/Heap/AnchoredGroup.left_change_isomorphism` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The map left(o, p) sends x to T(p, o, x). With q = o the second part says that going from o to p and back changes nothing.

This is Omega.Heap.Laws.leftBaseChange_isIso together with Omega.Heap.Laws.leftBaseChange_comp.

**Theorem 1.5 (When the outer entries can be exchanged).**

$$\operatorname{HeapLaws}\left(T\right) \Rightarrow {(\forall o, {(\exists x, y, z, \operatorname{T}\left(x, y, z\right) \ne \operatorname{T}\left(z, y, x\right))} \Leftrightarrow {(\exists x, z, \operatorname{T}\left(x, o, z\right) \ne \operatorname{T}\left(z, o, x\right))})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/Heap/AnchoredGroup.outer_order_matters_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The right side says that the group anchored at o is not commutative. The answer is therefore the same at every base point.

This is Omega.Heap.Laws.noncommutative_iff.

## References

- Truth anchor: `D5/S3/Algebra/Heap/AnchoredGroup.anchored_group_laws`
- Truth anchor: `D5/S3/Algebra/Heap/AnchoredGroup.heap_laws_iff_group`
- Truth anchor: `D5/S3/Algebra/Heap/AnchoredGroup.left_change_isomorphism`
- Truth anchor: `D5/S3/Algebra/Heap/AnchoredGroup.outer_order_matters_iff`
- Truth anchor: `D5/S3/Algebra/Heap/AnchoredGroup.right_change_isomorphism`
