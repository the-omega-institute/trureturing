# The remaining marked exponent digit is a signed socle transfer

## Abstract

The remaining marked exponent digit is a signed socle transfer

**Theorem 1.1 (The even-width cyclic socle has no reflection-fixed marker).**

Lean statement: `D5/S3/Arith/CyclotomicFields/OrdinaryMarkedSocle.even_width_marked_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/OrdinaryMarkedSocle.even_width_marked_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal rotation-defect shift kills every coefficient except the last. At even width that coefficient has odd reflection sign and vanishes in an odd-primary group.

**Theorem 1.2 (A nonzero marked socle coefficient survives precisely at full last width).**

Lean statement: `D5/S3/Arith/CyclotomicFields/OrdinaryMarkedSocle.marked_truncation_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/OrdinaryMarkedSocle.marked_truncation_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In the quotient chart, the actual marker is supported at the last basis position. Truncating any position removes it; full width preserves it.

**Theorem 1.3 (Actual trace image and top exponent kill the lower p-multiples).**

Lean statement: `D5/S3/Arith/CyclotomicFields/OrdinaryMarkedSocle.extension_kills_base_digit`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/OrdinaryMarkedSocle.extension_kills_base_digit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When the upper class exponent divides p to depth n and extension has image in its final additive layer, the map factors through the actual base mod-p class quotient. The lower group itself need not have exponent p at the critical width.

**Theorem 1.4 (Adjacent extension carries the final additive layer onto the next).**

Lean statement: `D5/S3/Arith/CyclotomicFields/OrdinaryMarkedSocle.last_layer_surjects`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/OrdinaryMarkedSocle.last_layer_surjects` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the adjacent image is all p-multiples, multiplying before extension exhibits every element in the next final additive layer. Its cyclic width cannot increase.

**Theorem 1.5 (The precise above-threshold exponent is read by a lower marked extension).**

Lean statement: `D5/S3/Arith/CyclotomicFields/OrdinaryMarkedSocle.marked_exponent_transfer`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/OrdinaryMarkedSocle.marked_exponent_transfer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The higher marked exponent test is equivalent to the smaller exponent test on the extended lower marker, after consuming the actual trace equality. The class-field realization of that equality is written.

In the signed finite model the alternating chart starts with positive sign. If the width is even, the terminal line then has negative sign, so a reflection-fixed marker vanishes. Applying this result to a tower requires an identification of the actual marker with a vector in that specific chart and the stated extension-image hypotheses.

At odd width the finite last-layer test uses the supplied nonzero base marker and the full supported terminal width. Applying the test to actual class groups requires proofs of the norm and extension identities and an identification of the base marker. The relation of that marker to norms of integral golden units remains an arithmetic question in this delivery.

If every adjacent extension has the stated image of all p-multiples, it surjects on the next final additive layer. Under those hypotheses the corresponding layer cardinalities are nonincreasing.

## References

- Truth anchor: `D5/S3/Arith/CyclotomicFields/OrdinaryMarkedSocle.even_width_marked_zero`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/OrdinaryMarkedSocle.extension_kills_base_digit`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/OrdinaryMarkedSocle.last_layer_surjects`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/OrdinaryMarkedSocle.marked_exponent_transfer`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/OrdinaryMarkedSocle.marked_truncation_iff`
