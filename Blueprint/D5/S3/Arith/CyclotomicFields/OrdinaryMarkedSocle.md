# The remaining marked exponent digit is a signed socle transfer

## Abstract

The remaining marked exponent digit is a signed socle transfer

**Theorem 1.1 (Vanishing at even width under the specified reflection).**

Lean statement: `D5/S3/Arith/CyclotomicFields/OrdinaryMarkedSocle.even_width_marked_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/OrdinaryMarkedSocle.even_width_marked_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A vector supported below the width and killed by the literal shift can only have a terminal coefficient. If the width is even and the vector is fixed by reflection with sign (−1)^i at index i, the terminal coefficient equals its negative. The hypothesis excluding additive 2-torsion forces it to vanish.

**Theorem 1.2 (A nonzero marked socle coefficient survives precisely at full last width).**

Lean statement: `D5/S3/Arith/CyclotomicFields/OrdinaryMarkedSocle.marked_truncation_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/OrdinaryMarkedSocle.marked_truncation_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a vector with the stated support and shift hypotheses, truncation to a width at most the original width is nonzero exactly when the two widths agree and the terminal coefficient is nonzero.

**Theorem 1.3 (Actual trace image and top exponent kill the lower p-multiples).**

Lean statement: `D5/S3/Arith/CyclotomicFields/OrdinaryMarkedSocle.extension_kills_base_digit`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/OrdinaryMarkedSocle.extension_kills_base_digit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When the upper class exponent divides p to depth n and extension has image in its final additive layer, the map factors through the actual base mod-p class quotient. The lower group itself need not have exponent p at the critical width.

**Theorem 1.4 (Existence of preimages in the preceding final layer).**

Lean statement: `D5/S3/Arith/CyclotomicFields/OrdinaryMarkedSocle.last_layer_surjects`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/OrdinaryMarkedSocle.last_layer_surjects` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For n>0, if every p-multiple in the target lies in the image of extension, every p^n multiple has a preimage that is a p^(n−1) multiple.

**Theorem 1.5 (Comparing the two exponent tests using a supplied transfer identity).**

Lean statement: `D5/S3/Arith/CyclotomicFields/OrdinaryMarkedSocle.marked_exponent_transfer`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/OrdinaryMarkedSocle.marked_exponent_transfer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Given the stated equality between the extended lower marker and the multiple of the upper marker, multiplication by p^i gives the exact equivalence of the two vanishing tests.

In the signed finite model the alternating chart starts with positive sign. If the width is even, the terminal line then has negative sign, so a reflection-fixed marker vanishes. Applying this result to a tower requires an identification of the actual marker with a vector in that specific chart and the stated extension-image hypotheses.

At odd width the finite last-layer test uses the supplied nonzero base marker and the full supported terminal width. Applying the test to actual class groups requires proofs of the norm and extension identities and an identification of the base marker. The relation of that marker to norms of integral golden units remains an arithmetic question in this delivery.

If every adjacent extension has the stated image of all p-multiples, it surjects on the next final additive layer. Under those hypotheses the corresponding layer cardinalities are nonincreasing.

## References

- Truth anchor: `D5/S3/Arith/CyclotomicFields/OrdinaryMarkedSocle.even_width_marked_zero`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/OrdinaryMarkedSocle.extension_kills_base_digit`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/OrdinaryMarkedSocle.last_layer_surjects`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/OrdinaryMarkedSocle.marked_exponent_transfer`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/OrdinaryMarkedSocle.marked_truncation_iff`
