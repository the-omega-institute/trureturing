# Reciprocal four-contact gauge obstruction

## Abstract

ReciprocalFourGauge

**Definition 1.1 (Homogeneous absolute gauge relation).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/ReciprocalFourGauge.FloorGain`

*Formalization.* `D5/S3/Quantum/Recovery/Projection/ReciprocalFourGauge.FloorGain` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For two positive gauge coordinates the floor times the larger gauge equals the symmetric coefficient times the smaller gauge.

**Theorem 1.2 (Literal directed routes imply absolute gains).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/ReciprocalFourGauge.floorGain_of_routes`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/ReciprocalFourGauge.floorGain_of_routes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two exact directed route mismatches, symmetric coefficient above the positive floor, and at least one route at the floor yield the homogeneous ordered gain relation.

**Theorem 1.3 (Four-contact gauge product).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/ReciprocalFourGauge.four_gain_product`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/ReciprocalFourGauge.four_gain_product` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For two orthogonal route pairs and the specified positive and negative cross-coefficients, both possible gauge orders force the reciprocal product of the adjacent and opposing edges.

**Theorem 1.4 (Reciprocal four-gain contradiction).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/ReciprocalFourGauge.reciprocal_four_gain_obstruction`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/ReciprocalFourGauge.reciprocal_four_gain_obstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Opposite selected charts each force a product one; reciprocal magnitude products contradict the resulting two strict inequalities.

**Definition 1.5 (Finite true contact chart).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/ReciprocalFourGauge.FourContactChart`

*Formalization.* `D5/S3/Quantum/Recovery/Projection/ReciprocalFourGauge.FourContactChart` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Four selected labels carry positive gauges, symmetric coefficients, directed route values, exact mismatch and one floor route per distinct pair.

**Theorem 1.6 (Two literal route charts cannot coexist).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/ReciprocalFourGauge.reciprocal_charts_impossible`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/ReciprocalFourGauge.reciprocal_charts_impossible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Applies actual directed mismatch and one-sided floor data to each of two selected four-contact charts, giving the reciprocal-gain contradiction.

**Theorem 1.7 (Orthobases selected contact obstruction).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/ReciprocalFourGauge.orthobases_charts_impossible`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/ReciprocalFourGauge.orthobases_charts_impossible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Literal signed coefficients for two orthobases and reciprocal positive magnitudes contradict the existence of both selected four-contact charts. Actual forced selection and geometric balance remain written mathematics.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/Projection/ReciprocalFourGauge.FloorGain`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/ReciprocalFourGauge.FourContactChart`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/ReciprocalFourGauge.floorGain_of_routes`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/ReciprocalFourGauge.four_gain_product`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/ReciprocalFourGauge.orthobases_charts_impossible`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/ReciprocalFourGauge.reciprocal_charts_impossible`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/ReciprocalFourGauge.reciprocal_four_gain_obstruction`
