# Actual route price order and finite sign-class obstruction

## Abstract

ReciprocalPriceOrder

**Definition 1.1 (Cleared priced contact).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/ReciprocalPriceOrder.PricedContact`

*Formalization.* `D5/S3/Quantum/Recovery/Projection/ReciprocalPriceOrder.PricedContact` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The common positive branch coefficient and actual one-sided saturation, reverse cap and gauge mismatch encode the finite price contact.

**Theorem 1.2 (Exact gauge order from prices).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/ReciprocalPriceOrder.price_gauge_order`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/ReciprocalPriceOrder.price_gauge_order` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The cleared active route saturation and reverse cap force the normalized price ordering, including equal gauges at the floor.

**Theorem 1.3 (Upper price cannot co-contact both signs).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/ReciprocalPriceOrder.upper_price_contact_impossible`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/ReciprocalPriceOrder.upper_price_contact_impossible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An upper-price label with two coefficients at most one cannot co-contact a positive pair whose mutual coefficient exceeds one.

**Theorem 1.4 (Strict co-contact price betweenness).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/ReciprocalPriceOrder.contact_price_strict_between`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/ReciprocalPriceOrder.contact_price_strict_between` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The common nonpositive-dot label has a price strictly between the two co-supported positive-dot labels, including all possible price ties.

**Definition 1.5 (Literal directed price pair).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/ReciprocalPriceOrder.LiteralPricedPair`

*Formalization.* `D5/S3/Quantum/Recovery/Projection/ReciprocalPriceOrder.LiteralPricedPair` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Literal actual directed route values, symmetric product, one-sided floor, positive branch and price data, cleared caps and active saturation supply the pair chart.

**Definition 1.6 (Literal routes supply the cleared chart).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/ReciprocalPriceOrder.pricedContact_of_literal`

*Formalization.* `D5/S3/Quantum/Recovery/Projection/ReciprocalPriceOrder.pricedContact_of_literal` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The literal directed route data and normalized prices reduce to the cleared gauge-price chart by exact algebra.

**Definition 1.7 (Forced price triple).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/ReciprocalPriceOrder.ForcedPriceTriple`

*Formalization.* `D5/S3/Quantum/Recovery/Projection/ReciprocalPriceOrder.ForcedPriceTriple` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The three co-supported pairs carry literal actual route data and the sign coefficient comparisons. The geometric forced-contact argument remains written mathematics.

**Theorem 1.8 (Finite signed-class price obstruction).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/ReciprocalPriceOrder.finite_class_price_obstruction`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/ReciprocalPriceOrder.finite_class_price_obstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

From occupied finite sign classes and the forced triple property for every selected pair of copies, the attained maximum of the class minimum prices contradicts strict price betweenness.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/Projection/ReciprocalPriceOrder.ForcedPriceTriple`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/ReciprocalPriceOrder.LiteralPricedPair`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/ReciprocalPriceOrder.PricedContact`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/ReciprocalPriceOrder.contact_price_strict_between`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/ReciprocalPriceOrder.finite_class_price_obstruction`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/ReciprocalPriceOrder.price_gauge_order`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/ReciprocalPriceOrder.pricedContact_of_literal`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/ReciprocalPriceOrder.upper_price_contact_impossible`
