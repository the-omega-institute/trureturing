# The column matroid of the twelve endpoints

## Abstract

The explicit six-leg representation supplies the ranks and dependent transversals for the characteristic argument.

**Definition 1.1 (The spike after deleting the tip column).**

Lean statement: `D5/S3/Combinatorics/Matroids/Spikes/MoralesTipDeletion.matroid`

*Formalization.* `D5/S3/Combinatorics/Matroids/Spikes/MoralesTipDeletion.matroid` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The first five a-columns are the first five coordinate vectors. The sixth is their negative sum. The last coordinate vector is the tip direction, and each b-column is the corresponding a-column plus its field parameter times that direction. The twelve columns define the matroid on the two endpoints of each of six legs.

**Theorem 1.2 (Dimensions of the endpoint column spans).**

Lean statement: `D5/S3/Combinatorics/Matroids/Spikes/MoralesTipDeletion.endpointRanks`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/Spikes/MoralesTipDeletion.endpointRanks` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A full leg has dimension two, a pair of distinct legs meeting either anchor has dimension three, and a triple containing both anchors has dimension four. Joining an endpoint to the first anchor span gives dimension three, with the second anchor used for endpoints of the first.

**Theorem 1.3 (The all-second transversal is a basis).**

Lean statement: `D5/S3/Combinatorics/Matroids/Spikes/MoralesTipDeletion.allB_isBase`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/Spikes/MoralesTipDeletion.allB_isBase` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The six second endpoints have independent columns. Their span and the total ground have rank six, so their set is a matroid basis.

**Theorem 1.4 (The all-first transversal is dependent).**

Lean statement: `D5/S3/Combinatorics/Matroids/Spikes/MoralesTipDeletion.allA_dep`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/Spikes/MoralesTipDeletion.allA_dep` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The six first endpoint columns sum to zero. The resulting nontrivial dependence survives the deletion of the tip column.

**Theorem 1.5 (The three transversals that switch one pair are dependent).**

Lean statement: `D5/S3/Combinatorics/Matroids/Spikes/MoralesTipDeletion.switch_dep`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/Spikes/MoralesTipDeletion.switch_dep` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Keep the first endpoints in one of the three designated leg pairs and choose second endpoints on the other two pairs. The four selected field parameters sum to zero, so the selected columns are dependent.

**Theorem 1.6 (Every representation of the tip deletion has characteristic two).**

Lean statement: `D5/S3/Combinatorics/Matroids/Spikes/MoralesTipDeletion.ringChar_eq_two`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/Spikes/MoralesTipDeletion.ringChar_eq_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The concrete span ranks transfer to matroid ranks. Independence of the all-second transversal and the four dependent transversals supply the remaining hypotheses of `D5/S3/Combinatorics/Matroids/Spikes/MoralesMatroidBridge.ringChar_eq_two_of_endpointRanks`. The conclusion holds for any field and ambient vector space carrying a representation of this matroid.

## References

- Truth anchor: `D5/S3/Combinatorics/Matroids/Spikes/MoralesMatroidBridge.ringChar_eq_two_of_endpointRanks`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Spikes/MoralesTipDeletion.allA_dep`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Spikes/MoralesTipDeletion.allB_isBase`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Spikes/MoralesTipDeletion.endpointRanks`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Spikes/MoralesTipDeletion.matroid`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Spikes/MoralesTipDeletion.ringChar_eq_two`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Spikes/MoralesTipDeletion.switch_dep`
- Dependency: [D5/S3/Combinatorics/Matroids/Spikes/MoralesField](MoralesField.md)
- Dependency: [D5/S3/Combinatorics/Matroids/Spikes/MoralesMatroidBridge](MoralesMatroidBridge.md)
