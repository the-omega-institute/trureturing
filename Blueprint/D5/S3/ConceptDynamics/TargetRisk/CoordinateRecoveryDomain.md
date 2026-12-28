# Maximum domain for coordinatewise label recovery

## Abstract

The exact size of a finite Cartesian domain carrying a surjective label recoverable from every coordinate.

**Definition 1.1 (Separate coordinate decoders).**

Lean statement: `D5/S3/ConceptDynamics/TargetRisk/CoordinateRecoveryDomain.Recoverable`

*Formalization.* `D5/S3/ConceptDynamics/TargetRisk/CoordinateRecoveryDomain.Recoverable` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The label is surjective on a finite subset of the product. Each coordinate has its own decoder to the common label set.

**Definition 1.2 (Capacity of the reduced product).**

Lean statement: `D5/S3/ConceptDynamics/TargetRisk/CoordinateRecoveryDomain.capacity`

*Formalization.* `D5/S3/ConceptDynamics/TargetRisk/CoordinateRecoveryDomain.capacity` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a label set of size r, an alphabet of size a contributes the factor (a − r) + 1 with natural subtraction. Take the product of the factors and add r − 1.

**Theorem 1.3 (Every recoverable domain obeys the bound).**

Lean statement: `D5/S3/ConceptDynamics/TargetRisk/CoordinateRecoveryDomain.card_le`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/TargetRisk/CoordinateRecoveryDomain.card_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finite coordinate index, finite alphabets, and a finite label set, the domain size is at most the reduced-product capacity. An empty label set forces the domain to be empty.

Choose one full representative for each label. On each coordinate collapse the representative symbols to a single marker and keep the other symbols. A compressed word with a surviving symbol recovers its label through that symbol's coordinate decoder. The label then restores each erased marker. Words consisting entirely of markers are distinguished by their labels.

**Theorem 1.4 (Sharpness and alphabet size).**

Lean statement: `D5/S3/ConceptDynamics/TargetRisk/CoordinateRecoveryDomain.attainment_iff`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/TargetRisk/CoordinateRecoveryDomain.attainment_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a nonempty finite coordinate index, finite alphabets, and a nonempty finite label set, a surjective, independently decodable domain of the stated capacity exists exactly when each alphabet has at least as many symbols as there are labels. Each decoder is onto because the label is onto.

Reserve a distinct symbol for every label in every alphabet. One distinguished label takes the entire product of the surplus symbols together with its own reserved symbol on every axis. Each other label takes the single word of its reserved symbols. A nonempty index distinguishes those words. With zero coordinates there is just one word, so a surjective nonempty label must be a singleton. An empty label set forces an empty domain, whereas the displayed capacity is positive.

## References

- Truth anchor: `D5/S3/ConceptDynamics/TargetRisk/CoordinateRecoveryDomain.Recoverable`
- Truth anchor: `D5/S3/ConceptDynamics/TargetRisk/CoordinateRecoveryDomain.attainment_iff`
- Truth anchor: `D5/S3/ConceptDynamics/TargetRisk/CoordinateRecoveryDomain.capacity`
- Truth anchor: `D5/S3/ConceptDynamics/TargetRisk/CoordinateRecoveryDomain.card_le`
