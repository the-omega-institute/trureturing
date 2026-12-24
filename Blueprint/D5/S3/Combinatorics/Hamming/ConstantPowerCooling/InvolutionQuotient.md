# The free involution quotient

## Abstract

Row intersections in the quotient of a full packing.

**Theorem 1.1 (The row intersection bound is sharp for every pair).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/InvolutionQuotient.quotient_intersections`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/InvolutionQuotient.quotient_intersections` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The 56 rows each contain eleven points. Summing the squares of the 56 point degrees gives at least 6776 by the mean square inequality. Counting ordered row intersections gives at most 56 times 121, so distinct rows always meet in exactly two points.

**Theorem 1.2 (Projecting blocks to point orbits).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/InvolutionQuotient.involution_quotient`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/InvolutionQuotient.involution_quotient` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A block of odd size cannot be fixed. Linearity then keeps it disjoint from its mate. Each projected block has eleven points and meets another projected block in at most two points. The projection has fibers of size two on both points and blocks.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/InvolutionQuotient.involution_quotient`
- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/InvolutionQuotient.quotient_intersections`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/InvolutionCompletion](InvolutionCompletion.md)
