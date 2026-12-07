# An integer tiling criterion by difference valuations

## Abstract

An integer tiling criterion by difference valuations.

**Theorem 1.1 (Mem integersignature).**

Lean statement: `D5/S3/Combinatorics/IntegerTilings/IntegerSignature.mem_integerSignature`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerTilings/IntegerSignature.mem_integerSignature` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A vector occurs in the integer signature exactly when it is the vector of prime exponents of an absolute difference of distinct tile points.

**Theorem 1.2 (Gcd intcast).**

Lean statement: `D5/S3/Combinatorics/IntegerTilings/IntegerSignature.gcd_intCast`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerTilings/IntegerSignature.gcd_intCast` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For nonzero modulus N, reducing an integer modulo N preserves the gcd of its absolute value with N.

**Theorem 1.3 (Pullback complement).**

Lean statement: `D5/S3/Combinatorics/IntegerTilings/IntegerSignature.pullback_complement`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerTilings/IntegerSignature.pullback_complement` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A bijective cyclic addition map gives each integer a unique tile point whose difference from it reduces to the cyclic complement.

**Theorem 1.4 (Integer tiles iff accepted).**

Lean statement: `D5/S3/Combinatorics/IntegerTilings/IntegerSignature.integer_tiles_iff_accepted`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerTilings/IntegerSignature.integer_tiles_iff_accepted` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For an integer set with more than one point, tiling is equivalent to the compressed graph's independence number times the tile cardinality equaling the graph order. In the forward direction enlarge a supported period so every occurring depth lies below its height. In the reverse direction use a modulus with each prime exponent one above its greatest occurring depth.

**Theorem 1.5 (Integer tiles iff canonical factorization).**

Lean statement: `D5/S3/Combinatorics/IntegerTilings/IntegerSignature.integer_tiles_iff_canonical_factorization`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerTilings/IntegerSignature.integer_tiles_iff_canonical_factorization` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For an integer set with more than one point, tiling is equivalent to a cyclic addition factorization at the period whose prime exponents are one greater than the maximal occurring difference valuations.

## References

- Truth anchor: `D5/S3/Combinatorics/IntegerTilings/IntegerSignature.gcd_intCast`
- Truth anchor: `D5/S3/Combinatorics/IntegerTilings/IntegerSignature.integer_tiles_iff_accepted`
- Truth anchor: `D5/S3/Combinatorics/IntegerTilings/IntegerSignature.integer_tiles_iff_canonical_factorization`
- Truth anchor: `D5/S3/Combinatorics/IntegerTilings/IntegerSignature.mem_integerSignature`
- Truth anchor: `D5/S3/Combinatorics/IntegerTilings/IntegerSignature.pullback_complement`
- Dependency: [D5/S3/Combinatorics/IntegerTilings/CRTWords](CRTWords.md)
- Dependency: [D5/S3/Combinatorics/IntegerTilings/SignatureCompression](SignatureCompression.md)
