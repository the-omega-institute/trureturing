# Bare-Chair Telescoping Addresses

## Abstract

Twenty levels of bare-chair subdivision and corner telescoping give a unique voxel address.

**Theorem 1.1 (A unique 64-bit word for every voxel at fixed header).**

$$\forall (h : \operatorname{BitVec}\left(4\right)), \forall (p : \operatorname{Fin}\left(3\right) \to \mathbb{Z}), \operatorname{inBox}\left(2^{20}, p\right) \Rightarrow \operatorname{ExistsUnique}\left(((w : \operatorname{BitVec}\left(64\right)) \mapsto \operatorname{extractLsb}\left(w, 60, 4\right) = h \land \operatorname{decodeAddress}\left(w\right) = p)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/ChairTelescopingAddresses.unique_address` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A word consists of a four-bit header followed by twenty three-bit digits. The decoder reads the low sixty bits and starts in the all-upper orientation. It uses the first nineteen digits for child placements and the last digit for the leaf. When the leaf would land in the missing corner, discard the last digit and apply the same decoder inside that corner. Within each shell, unique ownership follows from the bare-chair subdivision. The header is preserved in the word.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/ChairTelescopingAddresses.unique_address`
- Dependency: [D5/S3/Combinatorics/Polycubes/BareChair](BareChair.md)
