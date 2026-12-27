# Read the ordinary suffix of the bi-tag terminal tape

## Abstract

Decode the ordinary letter suffix of a tape with the specified terminal layout.

**Theorem 1.1 (Decode the specified terminal suffix).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagTerminalSuffix.decode_ordinary_suffix`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagTerminalSuffix.decode_ordinary_suffix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a positive tag count, the decoder returns the last tag and the ordinary letters in order when the complete tape has the specified layout. The right half starts with a blank and arbitrary earlier cells, then has two separators, a positive run of zero bits, a separator, the ordinary letter blocks, and three zero bits. The left half and the number of far-right padding blanks are arbitrary.

## References

- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagTerminalSuffix.decode_ordinary_suffix`
- Dependency: [D5/S0/Computability/WordNetwork/BiTagTerminalReadout](BiTagTerminalReadout.md)
