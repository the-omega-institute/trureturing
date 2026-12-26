# Marked Cayley quotient fixed classes and genus visibility

## Abstract

Marked Cayley quotient fixed classes and genus visibility

**Theorem 1.1 (Exact negative-reflection fixed lift from the positive marked augmentation image).**

Lean statement: `D5/S3/Arith/CyclotomicFields/MarkedCayleyQuotient.marked_cayley_negative_fixed_lift`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/MarkedCayleyQuotient.marked_cayley_negative_fixed_lift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On the actual supplied additive quotient, every positive-reflection marked augmentation element corresponds to exactly one negative-reflection fixed quotient element, through the Cayley value of any lift. The proof consumes the protected Cayley reflection identity, uses explicit odd-order doubling hypotheses, and proves equivalence of vanishing of these two subgroups. The marked subgroup is fixed and contains every absolute negative-reflection fixed element. The attachment to relative integral-unit norms and the sign reversal of their reflection are separate written number-field arguments.

**Theorem 1.2 (Exact genus visibility in a marked quotient).**

Lean statement: `D5/S3/Arith/CyclotomicFields/MarkedCayleyQuotient.marked_genus_visibility`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/MarkedCayleyQuotient.marked_genus_visibility` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual supplied genus map and marked reduction have exact kernels, and commute with the quotient maps. These imply the exact genus kernel in the marked quotient and characterize which genus coordinates have a fixed representative by membership of the augmentation in its second image. This is a native finite additive model, not the class-field or unit-norm identification.

## References

- Truth anchor: `D5/S3/Arith/CyclotomicFields/MarkedCayleyQuotient.marked_cayley_negative_fixed_lift`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/MarkedCayleyQuotient.marked_genus_visibility`
- Dependency: [D5/S3/Arith/CyclotomicFields/OrdinaryGoldenGenus](OrdinaryGoldenGenus.md)
