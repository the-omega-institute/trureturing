# Even sizes among powers of two

## Abstract

Even sizes among powers of two.

**Theorem 1.1 (Power tiles not even).**

Lean statement: `D5/S3/Combinatorics/IntegerTilings/PowerEven.power_tiles_not_even`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerTilings/PowerEven.power_tiles_not_even` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An exponent set of even size at least four yields no tile. In a least cyclic period, dilation isolates the smallest exponent and bounds the 2-primary height. Projecting the complement to the weighted coordinate modulo 2^h at that height forces a tile of even size to have two points.

## References

- Truth anchor: `D5/S3/Combinatorics/IntegerTilings/PowerEven.power_tiles_not_even`
- Dependency: [D5/S3/Combinatorics/IntegerTilings/PowerSignatures](PowerSignatures.md)
