# Ordered true co-contact triangle and duplicate midpoint

## Abstract

OrderedGaugeTriangle

**Theorem 1.1 (Exact ordered route triangle product).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/OrderedGaugeTriangle.ordered_route_product`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/OrderedGaugeTriangle.ordered_route_product` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Literal directed route data for three co-supported labels and their price ordering imply the exact outer coefficient product.

**Theorem 1.2 (Ordered route sign constraints).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/OrderedGaugeTriangle.ordered_route_constraints`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/OrderedGaugeTriangle.ordered_route_constraints` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The outer coefficient dominates both inner coefficients; two inner coefficients at least one force the outer coefficient above one.

**Theorem 1.3 (Duplicate cross midpoint and price).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/OrderedGaugeTriangle.duplicate_cross_middle`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/OrderedGaugeTriangle.duplicate_cross_middle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two unequal duplicate route gauges and equal third-label coefficients force the third price strictly between the copies, and the exact coefficient midpoint identity.

**Theorem 1.4 (Equal co-contact gauges force floor).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/OrderedGaugeTriangle.equal_gauge_floor`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/OrderedGaugeTriangle.equal_gauge_floor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Literal directed routes with equal positive gauges yield a symmetric coefficient exactly at the floor.

**Theorem 1.5 (Duplicate contact other-pair floor).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/OrderedGaugeTriangle.duplicate_other_pair_floor`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/OrderedGaugeTriangle.duplicate_other_pair_floor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Any two other co-supported labels joined to the duplicate pair by equal cross coefficients share their cross coefficient and gauge, and their mutual coefficient is exactly the floor. The geometric support reduction and exhaustive price-order search remain separate written exact certificates.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/Projection/OrderedGaugeTriangle.duplicate_cross_middle`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/OrderedGaugeTriangle.duplicate_other_pair_floor`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/OrderedGaugeTriangle.equal_gauge_floor`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/OrderedGaugeTriangle.ordered_route_constraints`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/OrderedGaugeTriangle.ordered_route_product`
- Dependency: [D5/S3/Quantum/Recovery/Projection/ReciprocalPriceOrder](ReciprocalPriceOrder.md)
