# Read the ordinary suffix of the bi-tag terminal tape

## Abstract

The fixed terminal decoder recovers the ordinary letter suffix written at halt.

**Theorem 1.1 (Read the produced terminal suffix).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagTerminalSuffix.decode_ordinary_suffix`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagTerminalSuffix.decode_ordinary_suffix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The synchronized halt writes the letters in their ordinary representation, presents a positive marker between the two separators and the letters, and allows exterior blanks. Reversing the ordinary blocks identifies this suffix with the terminal decoder's exact input layout.

## References

- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagTerminalSuffix.decode_ordinary_suffix`
- Dependency: [D5/S0/Computability/WordNetwork/BiTagTerminalReadout](BiTagTerminalReadout.md)
