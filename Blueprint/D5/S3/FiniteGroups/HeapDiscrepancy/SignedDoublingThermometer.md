# Signed doubling in a group heap

## Abstract

Which torsion equations can a fixed number of ternary comparisons read?

Write the group heap as H(x,y,z)=xy⁻¹z. From an origin o and a base b, the coefficient a names (bo⁻¹)ᵃo. For the current point u, H(u,o,u) doubles a and H(u,b,u) reads a+a−1 in one operation. Ceil-halving the target exponent chooses the preceding coefficient and the parity chooses the row.

**Theorem 1.1 (A fixed-length torsion measurement).**

Lean statement: `D5/S3/FiniteGroups/HeapDiscrepancy/SignedDoublingThermometer.measurement_spec`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/HeapDiscrepancy/SignedDoublingThermometer.measurement_spec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For 1 ≤ j ≤ 2ʳ, the recursively constructed list has r comparisons. At positive budget, force the output of the final row to be o. The list passes exactly when (bo⁻¹)ʲ is the identity. The hold H(b,o,o)=b fills unused slots. At budget zero, j=1 and the test is b=o.

**Theorem 1.2 (The first row determines both labels).**

Lean statement: `D5/S3/FiniteGroups/HeapDiscrepancy/SignedDoublingThermometer.measurement_injective`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/HeapDiscrepancy/SignedDoublingThermometer.measurement_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive budget r and j ≤ 2ʳ, the first row is either a hold or an even doubling. Its middle and left entries recover the origin and base.

For j=5 the three successive coefficients after the base are 2, 3 and 5. The last output is constrained to the origin. [English and Chinese examples](https://github.com/the-omega-institute/trureturing-books/commit/b9cdbddfaa079e9f50b42de7a413a14bf88077e0)

## References

- Truth anchor: `D5/S3/FiniteGroups/HeapDiscrepancy/SignedDoublingThermometer.measurement_injective`
- Truth anchor: `D5/S3/FiniteGroups/HeapDiscrepancy/SignedDoublingThermometer.measurement_spec`
