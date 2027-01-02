# Mersenne binary weight obstruction

## Abstract

Exact literal binary weight obstruction and all interior Mersenne half-slope signed-digit states.

**Definition 1.1 (weight).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialMersenne.weight`

*Formalization.* `D5/S3/Arith/Binomial/ShiftedBinomialMersenne.weight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Actual number of one bits in the fixed-width binary expansion.

**Theorem 1.2 (weight le).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialMersenne.weight_le`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialMersenne.weight_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Binary Hamming weight is bounded by word width.

**Theorem 1.3 (weight low).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialMersenne.weight_low`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialMersenne.weight_low` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A leading zero preserves binary Hamming weight.

**Theorem 1.4 (weight top).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialMersenne.weight_top`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialMersenne.weight_top` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A leading one increases Hamming weight by exactly one.

**Theorem 1.5 (weight all ones).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialMersenne.weight_all_ones`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialMersenne.weight_all_ones` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The all-ones binary word has full Hamming weight.

**Theorem 1.6 (weight max eq).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialMersenne.weight_max_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialMersenne.weight_max_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Full binary Hamming weight forces the all-ones word.

**Theorem 1.7 (weight single zero).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialMersenne.weight_single_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialMersenne.weight_single_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Weight one below full width is exactly one missing bit.

**Theorem 1.8 (binary weight step).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialMersenne.binary_weight_step`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialMersenne.binary_weight_step` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each literal Mersenne binary digit transition cannot increase Hamming weight.

**Definition 1.9 (upper).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialMersenne.upper`

*Formalization.* `D5/S3/Arith/Binomial/ShiftedBinomialMersenne.upper` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Actual Mersenne upper slope 2^(r+2)-1.

**Definition 1.10 (lower).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialMersenne.lower`

*Formalization.* `D5/S3/Arith/Binomial/ShiftedBinomialMersenne.lower` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Actual Mersenne half-slope 2^(r+1)-1.

**Theorem 1.11 (slopes pos).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialMersenne.slopes_pos`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialMersenne.slopes_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal Mersenne slopes are positive and strictly ordered.

**Theorem 1.12 (actual binary step).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialMersenne.actual_binary_step`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialMersenne.actual_binary_step` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual signed-digit core Step has exactly the three binary update possibilities used by the weight proof.

**Theorem 1.13 (reach weight lower).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialMersenne.reach_weight_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialMersenne.reach_weight_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every actual reachable interior word must have at least the target Hamming weight.

**Theorem 1.14 (missing bit reach).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialMersenne.missing_bit_reach`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialMersenne.missing_bit_reach` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every single-zero word reaches the actual Mersenne target through literal rotations.

**Theorem 1.15 (mersenne interior iff weight).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialMersenne.mersenne_interior_iff_weight`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialMersenne.mersenne_interior_iff_weight` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Unconditional exact actual reachability iff Hamming weight is one below full width in the entire strict interior.

## References

- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialMersenne.actual_binary_step`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialMersenne.binary_weight_step`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialMersenne.lower`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialMersenne.mersenne_interior_iff_weight`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialMersenne.missing_bit_reach`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialMersenne.reach_weight_lower`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialMersenne.slopes_pos`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialMersenne.upper`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialMersenne.weight`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialMersenne.weight_all_ones`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialMersenne.weight_le`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialMersenne.weight_low`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialMersenne.weight_max_eq`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialMersenne.weight_single_zero`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialMersenne.weight_top`
- Dependency: [D5/S3/Arith/Binomial/ShiftedBinomialCore](ShiftedBinomialCore.md)
