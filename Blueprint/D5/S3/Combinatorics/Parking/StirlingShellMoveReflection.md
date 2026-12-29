# Smallest-label shell reflects all three designated raw moves

## Abstract

StirlingShellMoveReflection

**Theorem 1.1 (Nontrivial shell transposition reflects to an actual interior raw move).**

Lean statement: `D5/S3/Combinatorics/Parking/StirlingShellMoveReflection.shell_swap_reflect`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Parking/StirlingShellMoveReflection.shell_swap_reflect` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Distinctness excludes identity and the shell head forces both transposed labels above 1. Decrementing the labels and commuting the maps yields the actual raw interior transposition.

**Theorem 1.2 (Entire inner interval relocation reflects at its interior gap).**

Lean statement: `D5/S3/Combinatorics/Parking/StirlingShellMoveReflection.shell_reloc_inner`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Parking/StirlingShellMoveReflection.shell_reloc_inner` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

First and last designated indices shift by one. The extracted block is nonempty and has no label 1. Consequently reinsertion at either exterior gap cannot produce a shell. At any remaining gap the exact block, rest and reinsertion formula descends to the interior.

**Theorem 1.3 (Entire disjoint inner interval exchange reflects literally).**

Lean statement: `D5/S3/Combinatorics/Parking/StirlingShellMoveReflection.shell_exchange_inner`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Parking/StirlingShellMoveReflection.shell_exchange_inner` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The four designated indices shift by one, preserving the left-to-right disjointness guard. The five slices in the actual exchange formula then commute with translation and the outer shell.

**Theorem 1.4 (All nontrivial raw moves between shells reflect to actual Stirling interior raw moves).**

Lean statement: `D5/S3/Combinatorics/Parking/StirlingShellMoveReflection.shell_raw_move_reflect`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Parking/StirlingShellMoveReflection.shell_raw_move_reflect` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The Stirling count condition makes every designated interior label present and all interior labels positive. Outer-label relocation is the whole-word identity; the enclosing interval cannot be exchanged with a disjoint inner interval. The remaining three literal operations descend by the preceding proofs. Forced inverse displacement and shell-fibre rigidity are separate results.

## References

- Truth anchor: `D5/S3/Combinatorics/Parking/StirlingShellMoveReflection.shell_exchange_inner`
- Truth anchor: `D5/S3/Combinatorics/Parking/StirlingShellMoveReflection.shell_raw_move_reflect`
- Truth anchor: `D5/S3/Combinatorics/Parking/StirlingShellMoveReflection.shell_reloc_inner`
- Truth anchor: `D5/S3/Combinatorics/Parking/StirlingShellMoveReflection.shell_swap_reflect`
- Dependency: [D5/S3/Combinatorics/Parking/StirlingOrbitSeed](StirlingOrbitSeed.md)
