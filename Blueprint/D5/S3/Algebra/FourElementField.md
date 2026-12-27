# The field with four elements in bits

## Abstract

The field with four elements in two-bit coordinates, with addition computed on each bit.

The four elements are 0, 1, w and w + 1, and they have the codes 0, 1, 2 and 3. The code of a is twice the bit high(a) plus the bit low(a), and element(g, p) is the element with the high bit g and the low bit p.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (The field laws).**

$$\left(\left(ringLaws \land {(\forall a, a \cdot \operatorname{inv}\left(a\right) = 1 \Leftrightarrow \left(\neg {(a = 0)}\right))}\right) \land {(\forall a, a^{3} = 1 \Leftrightarrow \left(\neg {(a = 0)}\right))}\right) \land w^{2} = w + 1$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/FourElementField.field_laws` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The statement ringLaws says that addition and multiplication satisfy the laws of a commutative ring with zero 0 and one 1, in which every element is its own negative. The second part gives an inverse of every nonzero element. The third says that the nonzero elements are the roots of a³ = 1.

The last equation and the ring laws determine the whole multiplication table.

This combines ringLaws, mul_inv_iff, cube_eq_one_iff and two_mul_two of Omega.F4.

**Theorem 1.2 (Addition is exclusive or on the codes).**

$${(\forall a, b, \operatorname{code}\left(a\right) = 2 \cdot \operatorname{high}\left(a\right) + \operatorname{low}\left(a\right) \land a + b = \operatorname{element}\left(\operatorname{xor}\left(\operatorname{high}\left(a\right), \operatorname{high}\left(b\right)\right), \operatorname{xor}\left(\operatorname{low}\left(a\right), \operatorname{low}\left(b\right)\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/FourElementField.addition_is_bitwise` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The operation xor is addition modulo two. There is no carry from the low bit to the high bit.

This combines Omega.F4.code_eq_bits and Omega.F4.add_eq_bits.

## References

- Truth anchor: `D5/S3/Algebra/FourElementField.addition_is_bitwise`
- Truth anchor: `D5/S3/Algebra/FourElementField.field_laws`
