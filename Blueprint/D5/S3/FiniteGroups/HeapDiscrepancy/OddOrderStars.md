# Commuting partners in an odd-order group

## Abstract

Which part of a commuting-partner count can already be read from the group order?

In a finite group, let a point return when its nth power is the identity. Assign s ordered partners to the point, each commuting with it. The point contributes the sth power of its centralizer size. At s = 0 it contributes one.

**Theorem 1.1 (The fourth residue of the partner count).**

Lean statement: `D5/S3/FiniteGroups/HeapDiscrepancy/OddOrderStars.centralizer_moment_mod_four`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/HeapDiscrepancy/OddOrderStars.centralizer_moment_mod_four` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a group of odd order, the sum is congruent modulo four to the number of returning points times the sth power of the group order. Pair each nonidentity return with its inverse. The two centralizers agree, and their sizes are odd by Lagrange's theorem. Replacing both contributions by the power of the group order changes the sum by a multiple of four. The identity already commutes with every element.

## References

- Truth anchor: `D5/S3/FiniteGroups/HeapDiscrepancy/OddOrderStars.centralizer_moment_mod_four`
