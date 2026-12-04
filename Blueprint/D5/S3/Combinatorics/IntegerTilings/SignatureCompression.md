# Compressing all unused depths

## Abstract

Compressing all unused depths.

**Theorem 1.1 (Indepnum congr).**

Lean statement: `D5/S3/Combinatorics/IntegerTilings/SignatureCompression.indepNum_congr`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerTilings/SignatureCompression.indepNum_congr` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An equivalence of finite vertex types preserving and reflecting adjacency preserves the independence number.

**Theorem 1.2 (Compressed acceptance).**

Lean statement: `D5/S3/Combinatorics/IntegerTilings/SignatureCompression.compressed_acceptance`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerTilings/SignatureCompression.compressed_acceptance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive bases and signatures contained below the specified heights, multiplying the graph's independence number by k gives the graph order exactly when the same equation holds after replacing all used depths by their ranks. At each deletion the two sides scale by the same positive base.

## References

- Truth anchor: `D5/S3/Combinatorics/IntegerTilings/SignatureCompression.compressed_acceptance`
- Truth anchor: `D5/S3/Combinatorics/IntegerTilings/SignatureCompression.indepNum_congr`
- Dependency: [D5/S3/Combinatorics/IntegerTilings/DigitDeletion](DigitDeletion.md)
