# Difference signatures for powers of two

## Abstract

Difference signatures for powers of two.

**Theorem 1.1 (Power strictmono).**

Lean statement: `D5/S3/Combinatorics/IntegerTilings/PowerSignatures.power_strictMono`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerTilings/PowerSignatures.power_strictMono` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Powers of two are strictly increasing on natural exponents.

**Theorem 1.2 (Powers card).**

Lean statement: `D5/S3/Combinatorics/IntegerTilings/PowerSignatures.powers_card`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerTilings/PowerSignatures.powers_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Passing from an exponent set to its set of integer powers preserves cardinality.

**Theorem 1.3 (Power diff label).**

Lean statement: `D5/S3/Combinatorics/IntegerTilings/PowerSignatures.power_diff_label`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerTilings/PowerSignatures.power_diff_label` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At every prime of an odd size k, the valuation of a power difference equals the valuation of 2 raised to the exponent gap minus one.

**Theorem 1.4 (Power signature).**

Lean statement: `D5/S3/Combinatorics/IntegerTilings/PowerSignatures.power_signature`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerTilings/PowerSignatures.power_signature` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At odd k, the difference signature of the powers equals the signature of the corresponding exponent pairs.

**Theorem 1.5 (Power tiles iff accepted).**

Lean statement: `D5/S3/Combinatorics/IntegerTilings/PowerSignatures.power_tiles_iff_accepted`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerTilings/PowerSignatures.power_tiles_iff_accepted` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An exponent set of odd cardinality greater than one gives a tile exactly when its difference signature is accepted by the compressed graph criterion.

**Theorem 1.6 (Tiles singleton).**

Lean statement: `D5/S3/Combinatorics/IntegerTilings/PowerSignatures.tiles_singleton`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerTilings/PowerSignatures.tiles_singleton` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every integer singleton tiles the integers by using all integers as translations.

**Theorem 1.7 (Tiles pair).**

Lean statement: `D5/S3/Combinatorics/IntegerTilings/PowerSignatures.tiles_pair`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerTilings/PowerSignatures.tiles_pair` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every integer pair tiles. When the points are distinct, take alternating blocks of length equal to their difference after shifting the smaller point to zero.

**Theorem 1.8 (Factorization two pow sub one).**

Lean statement: `D5/S3/Combinatorics/IntegerTilings/PowerSignatures.factorization_two_pow_sub_one`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerTilings/PowerSignatures.factorization_two_pow_sub_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For an odd prime p and positive gap t, write d for the order of 2 modulo p. The exponent of p in 2ᵗ − 1 vanishes unless d divides t. If d divides t, it equals the exponent in 2ᵈ − 1 plus the exponent in t divided by d.

## References

- Truth anchor: `D5/S3/Combinatorics/IntegerTilings/PowerSignatures.factorization_two_pow_sub_one`
- Truth anchor: `D5/S3/Combinatorics/IntegerTilings/PowerSignatures.power_diff_label`
- Truth anchor: `D5/S3/Combinatorics/IntegerTilings/PowerSignatures.power_signature`
- Truth anchor: `D5/S3/Combinatorics/IntegerTilings/PowerSignatures.power_strictMono`
- Truth anchor: `D5/S3/Combinatorics/IntegerTilings/PowerSignatures.power_tiles_iff_accepted`
- Truth anchor: `D5/S3/Combinatorics/IntegerTilings/PowerSignatures.powers_card`
- Truth anchor: `D5/S3/Combinatorics/IntegerTilings/PowerSignatures.tiles_pair`
- Truth anchor: `D5/S3/Combinatorics/IntegerTilings/PowerSignatures.tiles_singleton`
- Dependency: [D5/S3/Combinatorics/IntegerTilings/ExactSignatureCount](ExactSignatureCount.md)
- Dependency: [D5/S3/Combinatorics/IntegerTilings/IntegerSignature](IntegerSignature.md)
