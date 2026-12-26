# Natural certificates from 196611

## Abstract

Natural certificates from 196611

**Theorem 1.1 (Complete consecutive odd slots).**

Lean statement: `D5/S3/Arith/PrimitiveRoot/SmallPrimes/NaturalBlocks00/Block006.checked006`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/PrimitiveRoot/SmallPrimes/NaturalBlocks00/Block006.checked006` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The list contains exactly 16384 rows, one for each odd integer from 196611 through 229377. Every composite row supplies a proper divisor and excludes its support bit. Every prime row checks smaller supported root and factor references, complete factor stripping, and the returning and nonreturning modular powers. Strong induction on the complete prefix justifies those references.

## References

- Truth anchor: `D5/S3/Arith/PrimitiveRoot/SmallPrimes/NaturalBlocks00/Block006.checked006`
- Dependency: [D5/S3/Arith/PrimitiveRoot/SmallPrimes/StaticSupportKernel](../StaticSupportKernel.md)
