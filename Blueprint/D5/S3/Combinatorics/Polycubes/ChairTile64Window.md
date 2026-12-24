# ChairTile64 Window Round Trips

## Abstract

Extraction and deposit are inverse on the eight-bit window of a tile.

**Theorem 1.1 (Extraction recovers a deposited byte).**

$$\forall (b : \operatorname{BitVec}\left(8\right)), \operatorname{pext}\left(\operatorname{pdep}\left(b\right)\right) = b$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/ChairTile64Window.pext_pdep` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Deposit scatters the eight byte bits to positions 42, 43, 46, 47, 58, 59, 62 and 63, in that order. Extraction gathers them in the same order. Each position has exactly one source bit.

**Theorem 1.2 (Deposit after extraction keeps the window).**

$$\forall (w : \operatorname{BitVec}\left(64\right)), \operatorname{pdep}\left(\operatorname{pext}\left(w\right)\right) = \operatorname{bitwiseAnd}\left(w, windowMask\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/ChairTile64Window.pdep_pext` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The mask windowMask is 0xCC00CC0000000000. Each set bit of that mask marks one of the eight positions. Deposit restores the input at those positions and clears all other bits.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/ChairTile64Window.pdep_pext`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/ChairTile64Window.pext_pdep`
