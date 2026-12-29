# The group of signed rational unit quaternions

## Abstract

Signed rational unit quaternions form a group under the quaternion product, and the operation x ȳ z on them satisfies the heap laws with signs.

A signed rational unit quaternion is an integer quaternion divided by a positive integer whose square is its squared norm. Equality is equality of the represented quaternions, sign included, so a quaternion and its antipode are different. The product is mul and the conjugate is conj.

The mathematics belongs to OmegaMath, and the theorem below applies its proof.

**Theorem 1.1 (Group laws and heap laws with signs).**

$$\operatorname{GroupLaws}\left(\operatorname{mul}\left(\right), \operatorname{conj}\left(\right)\right) \land {(\forall x, y, z, u, v, \left(\operatorname{mul}\left(\operatorname{mul}\left(x, \operatorname{conj}\left(x\right)\right), z\right) = z \land \operatorname{mul}\left(\operatorname{mul}\left(x, \operatorname{conj}\left(z\right)\right), z\right) = x\right) \land \operatorname{mul}\left(\operatorname{mul}\left(\operatorname{mul}\left(\operatorname{mul}\left(x, \operatorname{conj}\left(y\right)\right), z\right), \operatorname{conj}\left(u\right)\right), v\right) = \operatorname{mul}\left(\operatorname{mul}\left(x, \operatorname{conj}\left(y\right)\right), \operatorname{mul}\left(\operatorname{mul}\left(z, \operatorname{conj}\left(u\right)\right), v\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RationalSpinor/SignedGroup.signed_group_and_heap_laws` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The unit of the group is the quaternion one and the inverse is the conjugate. With T(x, y, z) = x ȳ z the three equations are the heap laws.

This is Omega.PythSpinor.groupOps_laws together with Omega.PythSpinor.heap_laws.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/RationalSpinor/SignedGroup.signed_group_and_heap_laws`
