# Balanced binary arguments for the numerical universal query

## Abstract

Balanced binary arguments for the numerical universal query

The wrapper keeps the selected program and builds code for its argument from the binary digits. It splits the digits into halves, computes the high half first, then applies the low half. The existing query mechanism loads the wrapper with argument zero.

**Theorem 1.1 (Preserve the complete partial result).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagBinaryQuery.exact_application`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagBinaryQuery.exact_application` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every numerical program and natural argument, decoding the wrapped query and applying it to zero gives exactly the original program's partial evaluation at the argument. Values and undefined results agree.

**Theorem 1.2 (Bound the wrapper syntax depth).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagBinaryQuery.application_depth`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagBinaryQuery.application_depth` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every numerical program and natural argument, the wrapper has depth at most one plus the larger of the program's depth and six plus the base-two ceiling logarithm of the argument's binary length. Depth counts constructor edges. The binary representation of zero is empty.

These claims concern the syntax and its partial semantics. The physical production-table space and the original interpreter's search through successive numerical fuel values are separate costs.

## References

- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagBinaryQuery.application_depth`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagBinaryQuery.exact_application`
- Dependency: [D5/S0/Computability/WordNetwork/BiTagUniversalSource](BiTagUniversalSource.md)
