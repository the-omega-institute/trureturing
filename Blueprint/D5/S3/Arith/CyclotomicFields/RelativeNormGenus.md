# Marked genus depth under relative norm

## Abstract

Marked genus depth under relative norm

**Theorem 1.1 (A marked upper anchor forces lower class-group thickness).**

Lean statement: `D5/S3/Arith/CyclotomicFields/RelativeNormGenus.lower_norm_order_dvd`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/RelativeNormGenus.lower_norm_order_dvd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Apply the invariant character to extension after the actual relative norm. The subgroup trace multiplies the primitive genus value by its degree, so the norm of the same anchor has order divisible by the remaining precision. In particular a depth-two genus value obstructs first appearance in the final layer.

**Theorem 1.2 (Wild first-layer rank two cannot carry an anchor of order divisible by p squared).**

Lean statement: `D5/S3/Arith/CyclotomicFields/RelativeNormGenus.first_layer_anchor_no_thickness`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/RelativeNormGenus.first_layer_anchor_no_thickness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With the actual transported first-layer norm polynomial and the quadratic Cayley relation on an even anchor, the constant coefficient is p and all other terms vanish modulo p squared. This rules out a thick rank-two first layer for odd p at least five. The class-group trace to the base and geometric-sum transport are an arithmetic interpretation, not a Lean class-field-theory result.

**Theorem 1.3 (The degree-weighted tame mate discrepancy is the literal second Cayley carry).**

Lean statement: `D5/S3/Arith/CyclotomicFields/RelativeNormGenus.cubic_mate_discrepancy`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/RelativeNormGenus.cubic_mate_discrepancy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For rotation of order three with zero full trace, the exact Cayley square is minus three on the whole carrier. When the degree-one anchor and its degree-two mate sum to a principal class, the discrepancy after subtracting twice the anchor is this second carry. This identifies what must be checked in the actual number field; nonzero genus alone does not imply nonzero discrepancy.

## References

- Truth anchor: `D5/S3/Arith/CyclotomicFields/RelativeNormGenus.cubic_mate_discrepancy`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/RelativeNormGenus.first_layer_anchor_no_thickness`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/RelativeNormGenus.lower_norm_order_dvd`
