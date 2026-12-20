# Bare-Chair Telescoping Addresses

## Abstract

Twenty levels of bare-chair subdivision and corner telescoping give a unique voxel address.

**Theorem 1.1 (A unique 64-bit word for every voxel at fixed header).**

$$\forall (h : \operatorname{BitVec}\left(4\right)), \forall (p : \operatorname{Fin}\left(3\right) \to \mathbb{Z}), \operatorname{inBox}\left(2^{20}, p\right) \Leftrightarrow \operatorname{ExistsUnique}\left(((w : \operatorname{BitVec}\left(64\right)) \mapsto \operatorname{extractLsbPrime}\left(w, 60, 4\right) = h \land \operatorname{decodeAddress}\left(w\right) = p)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/ChairTelescopingAddresses.unique_address` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The function extractLsbPrime takes a word, a low-bit offset, and a width. At offset sixty and width four it returns bits sixty through sixty-three. A word consists of a four-bit header followed by twenty three-bit digits. The decoder reads the low sixty bits and starts in the all-upper orientation. On the outer chair, nineteen digits select child placements and the last digit selects the leaf. If the last digit selects the missing corner, discard that digit and decode the shortened prefix inside the upper corner of the current cube. The bare-chair subdivision supplies unique ownership within each shell.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/ChairTelescopingAddresses.unique_address`
- Dependency: [D5/S3/Combinatorics/Polycubes/BareChair](BareChair.md)
