# Six-row generating function

## Abstract

The rational generating function for the six-row literal array counts.

**Definition 1.1 (Literal coefficient).**

Lean statement: `D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinSixRowSeries.literalCoefficient`

*Formalization.* `D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinSixRowSeries.literalCoefficient` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The constant term is zero. At positive width n the coefficient is the literal A233179 array count.

**Definition 1.2 (Unscaled denominator).**

Lean statement: `D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinSixRowSeries.denominator`

*Formalization.* `D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinSixRowSeries.denominator` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The polynomial has constant coefficient one. Its coefficient at lag j is minus the normalized lag from the six-row pair transfer.

**Definition 1.3 (Unscaled numerator).**

Lean statement: `D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinSixRowSeries.numerator`

*Formalization.* `D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinSixRowSeries.numerator` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The numerator is the finite convolution of the normalized sequence with the unscaled denominator. The width-one coefficient is 936 and the leading coefficient in degree 25 is -267300.

**Theorem 1.4 (Exact rational coefficients).**

$$\forall n: \operatorname{Nat}, \operatorname{literalCoefficient}\left(n\right) = \operatorname{coeff}\left(n, \operatorname{rescale}\left(64, \operatorname{numerator}\right) \cdot (\operatorname{C}\left(48\right) \cdot \operatorname{rescale}\left(64, \operatorname{denominator}\right))^{-1}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinSixRowSeries.rational_coefficients` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At width one the column graph is edgeless and the literal count is 1248. The connected-strip normalization applies at each width at least two. Multiplying the normalized series by the recurrence polynomial produces the verified prefix, then the literal recurrence makes every coefficient from degree 26 onward vanish. Rescaling by 64 and dividing by the constant factor 48 yields the stated coefficient identity at every degree.

## References

- Truth anchor: `D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinSixRowSeries.denominator`
- Truth anchor: `D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinSixRowSeries.literalCoefficient`
- Truth anchor: `D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinSixRowSeries.numerator`
- Truth anchor: `D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinSixRowSeries.rational_coefficients`
- Dependency: [D5/S3/Combinatorics/TraceAvoidingArrays/HardinA233179Ladder](../HardinA233179Ladder.md)
- Dependency: [D5/S3/Combinatorics/TraceAvoidingArrays/HardinThinGraphTransport](../HardinThinGraphTransport.md)
