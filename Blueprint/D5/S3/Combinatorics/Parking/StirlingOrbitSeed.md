# Exact Stirling displacement seed fibre and shell interior

## Abstract

StirlingOrbitSeed

The actual parking and Stirling definitions come from StirlingLuckyDisplacementSpectrum. This module formalizes the two-word seed fibre and the interior displacement projection used by the written infinite wrapper theorem. The forced shell inverse and all-order orbit statement are separate.

**Theorem 1.1 (Actual parking readout at an occupied prefix).**

Lean statement: `D5/S3/Combinatorics/Parking/StirlingOrbitSeed.disAux_zip`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Parking/StirlingOrbitSeed.disAux_zip` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The recursive readout is the actual zip of parked spots with preferences.

**Theorem 1.2 (Initial-lot displacement).**

Lean statement: `D5/S3/Combinatorics/Parking/StirlingOrbitSeed.disAux_empty`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Parking/StirlingOrbitSeed.disAux_empty` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The auxiliary readout at empty occupancy equals dis.

**Theorem 1.3 (Exact search completeness).**

Lean statement: `D5/S3/Combinatorics/Parking/StirlingOrbitSeed.mem_search_of_disAux_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Parking/StirlingOrbitSeed.mem_search_of_disAux_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every bounded actual word producing a prescribed displacement belongs to the prefix-pruned enumeration.

**Theorem 1.4 (Stirling predicate implies finite check).**

Lean statement: `D5/S3/Combinatorics/Parking/StirlingOrbitSeed.stirlingCheck_complete`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Parking/StirlingOrbitSeed.stirlingCheck_complete` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The bounded finite test follows from actual IsStirling.

**Theorem 1.5 (Finite check implies Stirling predicate).**

Lean statement: `D5/S3/Combinatorics/Parking/StirlingOrbitSeed.stirlingCheck_sound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Parking/StirlingOrbitSeed.stirlingCheck_sound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For words with bounded positive labels, the finite count and forbidden-sublist checks imply actual IsStirling.

**Theorem 1.6 (Finite exact seed search).**

Lean statement: `D5/S3/Combinatorics/Parking/StirlingOrbitSeed.seed_search_exact`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Parking/StirlingOrbitSeed.seed_search_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The displacement-pruned finite search and Stirling check retain precisely the two seed words.

**Theorem 1.7 (Exact actual two-word fibre).**

Lean statement: `D5/S3/Combinatorics/Parking/StirlingOrbitSeed.seed_fibre_exact`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Parking/StirlingOrbitSeed.seed_fibre_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The complete actual order-five Stirling displacement fibre is exactly the two exhibited words.

**Theorem 1.8 (Exact absence of any direct seed move).**

Lean statement: `D5/S3/Combinatorics/Parking/StirlingOrbitSeed.seed_no_raw_move`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Parking/StirlingOrbitSeed.seed_no_raw_move` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Enumerate global label transpositions, entire-interval reinsertions, and disjoint interval exchanges. Neither seed is a raw endpoint of the other.

**Theorem 1.9 (Actual seed fibre has no nontrivial single move).**

Lean statement: `D5/S3/Combinatorics/Parking/StirlingOrbitSeed.seed_fibre_move_rigid`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Parking/StirlingOrbitSeed.seed_fibre_move_rigid` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact two-word actual displacement fibre and absence of direct cross-moves imply any within-fibre move is trivial.

**Theorem 1.10 (Least vacant parking specification).**

Lean statement: `D5/S3/Combinatorics/Parking/StirlingOrbitSeed.firstFree_least`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Parking/StirlingOrbitSeed.firstFree_least` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual firstFree returns a vacant spot and every earlier allowed spot is occupied.

**Theorem 1.11 (Occupancy-set invariance).**

Lean statement: `D5/S3/Combinatorics/Parking/StirlingOrbitSeed.firstFree_mem_congr`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Parking/StirlingOrbitSeed.firstFree_mem_congr` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The parking choice depends only on occupancy membership, not the list order.

**Theorem 1.12 (Readout occupancy-set invariance).**

Lean statement: `D5/S3/Combinatorics/Parking/StirlingOrbitSeed.disAux_mem_congr`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Parking/StirlingOrbitSeed.disAux_mem_congr` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All subsequent actual displacements agree under equal occupied sets.

**Theorem 1.13 (Single parking translation).**

Lean statement: `D5/S3/Combinatorics/Parking/StirlingOrbitSeed.firstFree_shift`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Parking/StirlingOrbitSeed.firstFree_shift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Shifting positive preferences and occupied spots by one after parking label one translates the next spot exactly.

**Theorem 1.14 (Interior displacement invariance).**

Lean statement: `D5/S3/Combinatorics/Parking/StirlingOrbitSeed.disAux_shift`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Parking/StirlingOrbitSeed.disAux_shift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All positive interior preferences retain their actual displacements under the smaller-label wrapper.

**Theorem 1.15 (Append prefix projection).**

Lean statement: `D5/S3/Combinatorics/Parking/StirlingOrbitSeed.disAux_append_prefix`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Parking/StirlingOrbitSeed.disAux_append_prefix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Appending preferences does not change any existing displacement prefix.

**Theorem 1.16 (Exact shell interior readout).**

Lean statement: `D5/S3/Combinatorics/Parking/StirlingOrbitSeed.shell_dis_prefix`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Parking/StirlingOrbitSeed.shell_dis_prefix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The smallest-label shell has first displacement zero and all inner displacements unchanged; final displacement and forced inverse remain separate.

## References

- Truth anchor: `D5/S3/Combinatorics/Parking/StirlingOrbitSeed.disAux_append_prefix`
- Truth anchor: `D5/S3/Combinatorics/Parking/StirlingOrbitSeed.disAux_empty`
- Truth anchor: `D5/S3/Combinatorics/Parking/StirlingOrbitSeed.disAux_mem_congr`
- Truth anchor: `D5/S3/Combinatorics/Parking/StirlingOrbitSeed.disAux_shift`
- Truth anchor: `D5/S3/Combinatorics/Parking/StirlingOrbitSeed.disAux_zip`
- Truth anchor: `D5/S3/Combinatorics/Parking/StirlingOrbitSeed.firstFree_least`
- Truth anchor: `D5/S3/Combinatorics/Parking/StirlingOrbitSeed.firstFree_mem_congr`
- Truth anchor: `D5/S3/Combinatorics/Parking/StirlingOrbitSeed.firstFree_shift`
- Truth anchor: `D5/S3/Combinatorics/Parking/StirlingOrbitSeed.mem_search_of_disAux_eq`
- Truth anchor: `D5/S3/Combinatorics/Parking/StirlingOrbitSeed.seed_fibre_exact`
- Truth anchor: `D5/S3/Combinatorics/Parking/StirlingOrbitSeed.seed_fibre_move_rigid`
- Truth anchor: `D5/S3/Combinatorics/Parking/StirlingOrbitSeed.seed_no_raw_move`
- Truth anchor: `D5/S3/Combinatorics/Parking/StirlingOrbitSeed.seed_search_exact`
- Truth anchor: `D5/S3/Combinatorics/Parking/StirlingOrbitSeed.shell_dis_prefix`
- Truth anchor: `D5/S3/Combinatorics/Parking/StirlingOrbitSeed.stirlingCheck_complete`
- Truth anchor: `D5/S3/Combinatorics/Parking/StirlingOrbitSeed.stirlingCheck_sound`
- Dependency: [D5/S3/Combinatorics/StirlingLuckyDisplacementSpectrum](../StirlingLuckyDisplacementSpectrum.md)
