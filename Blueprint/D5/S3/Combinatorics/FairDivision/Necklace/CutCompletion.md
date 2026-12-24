# Maximum cuts of a partial sign word

## Abstract

The transformed run count determines the maximum number of cuts among full completions.

For a full word of length n, the number of adjacent sign changes plus the number of runs after toggling the signs at odd original indices equals n.

For a partial word, read the transformed signs only at specified positions. Every transformed completion contains that readout as a sublist. Fill each gap with the preceding transformed sign and fill the leading gap with the first specified transformed sign. Undo the parity transformation to obtain a completion attaining the upper bound.

**Definition 1.1 (Partial word).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.PartialWord`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.PartialWord` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

A finite list of optional Boolean signs in position order.

**Definition 1.2 (Extends).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.Extends`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.Extends` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

Two partial words extend in this order when they have the same length and every prescribed sign of the first remains prescribed in the second.

**Theorem 1.3 (Length eq).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.length_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.length_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

Extension preserves length.

**Theorem 1.4 (Get elem opt some).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.get_elem_opt_some`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.get_elem_opt_some` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

A specified sign appears unchanged at the same position in an extension.

**Theorem 1.5 (Extends iff length and lookup).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.extends_iff_length_and_lookup`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.extends_iff_length_and_lookup` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

Equal length and preservation of every prescribed sign characterize extension.

**Definition 1.6 (Completes).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.Completes`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.Completes` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

A full Boolean word completes a partial word when its list of specified entries extends that partial word.

**Theorem 1.7 (Length eq of completes).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.length_eq_of_completes`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.length_eq_of_completes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

A full completion has the same length as the partial word.

**Definition 1.8 (Parity sign).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.paritySign`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.paritySign` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

Toggle the sign if the position has odd parity.

**Definition 1.9 (Position parity).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.positionParity`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.positionParity` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

Start at the supplied parity and toggle once for every step along the word.

**Definition 1.10 (Parity transform).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.parityTransform`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.parityTransform` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

Toggle the signs at the odd zero-based positions and leave unspecified entries empty.

**Theorem 1.11 (Get elem opt parity transform).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.get_elem_opt_parity_transform`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.get_elem_opt_parity_transform` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

At any position in range, the optional entry is mapped by the parity sign operation. Out-of-range lookups stay out of range.

**Theorem 1.12 (Parity transform involutive).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.parity_transform_involutive`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.parity_transform_involutive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

Applying the partial parity transformation twice recovers the original list.

**Theorem 1.13 (Parity transform extends).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.parity_transform_extends`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.parity_transform_extends` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

Parity transformation preserves the extension relation.

**Definition 1.14 (Parity full).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.parityFull`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.parityFull` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

Toggle the signs at the odd zero-based positions of a full word.

**Theorem 1.15 (Parity full involutive).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.parity_full_involutive`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.parity_full_involutive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

Applying the full parity transformation twice recovers the original list.

**Theorem 1.16 (Parity transform map some).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.parity_transform_map_some`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.parity_transform_map_some` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

The partial and full parity transformations agree on fully specified lists.

**Definition 1.17 (Assigned).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.assigned`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.assigned` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

Read the prescribed signs in their original relative order.

**Definition 1.18 (Transformed assigned).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.transformedAssigned`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.transformedAssigned` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

Read prescribed signs after transforming at the original positional parity.

**Theorem 1.19 (Transformed assigned eq nil iff).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.transformed_assigned_eq_nil_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.transformed_assigned_eq_nil_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

The transformed readout is empty exactly when no position is prescribed.

**Theorem 1.20 (Transformed assigned sublist).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.transformed_assigned_sublist`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.transformed_assigned_sublist` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

Under extension, the earlier transformed readout is a sublist of the later one.

**Definition 1.21 (Run count).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.runCount`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.runCount` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

Count the nonempty constant runs of a Boolean list.

**Theorem 1.22 (Run count mono sublist).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.run_count_mono_sublist`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.run_count_mono_sublist` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

Taking a sublist cannot increase the number of runs.

**Theorem 1.23 (Head opt eq of sublist of run count eq).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.head_opt_eq_of_sublist_of_run_count_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.head_opt_eq_of_sublist_of_run_count_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

A sublist with as many runs as its containing list has the same optional first sign.

**Definition 1.24 (Transformed runs).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.transformedRuns`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.transformedRuns` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

Count runs of the prescribed signs after the original-position parity transformation.

**Definition 1.25 (First transformed sign).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.firstTransformedSign`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.firstTransformedSign` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

Read the first prescribed sign after the original-position parity transformation, if present.

**Theorem 1.26 (Transformed runs mono).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.transformed_runs_mono`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.transformed_runs_mono` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

A partial word extension cannot decrease the transformed run count.

**Theorem 1.27 (First transformed sign eq of runs eq).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.first_transformed_sign_eq_of_runs_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.first_transformed_sign_eq_of_runs_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

Comparable partial words with equal transformed run counts have the same optional first transformed sign.

**Definition 1.28 (Cut count).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.cutCount`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.cutCount` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

Count changes between consecutive signs in the full list.

**Theorem 1.29 (Cut count add run count parity).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.cut_count_add_run_count_parity`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.cut_count_add_run_count_parity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

The original cut count plus the transformed run count is the full word length.

**Definition 1.30 (Best completion).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.bestCompletion`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.bestCompletion` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

Fill the gaps in transformed coordinates with the preceding sign, using the first assigned sign for the leading gap and false when the support is empty, then undo the parity transformation.

**Theorem 1.31 (Best completion completes).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.best_completion_completes`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.best_completion_completes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

The chosen full word preserves every prescribed sign.

**Theorem 1.32 (Cut count le maximum).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.cut_count_le_maximum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.cut_count_le_maximum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

Every completion has cut count at most the partial word length minus the maximum of one and the transformed run count, using natural subtraction.

**Theorem 1.33 (Best completion cut count).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.best_completion_cut_count`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.best_completion_cut_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

The chosen completion attains the bound, including the empty word and empty support.

**Theorem 1.34 (Exact maximum for nonempty support).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.maximum_cut_nonempty_support`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.maximum_cut_nonempty_support` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

For nonempty support every completion has at most length minus transformed runs cuts. Some completion attains this number.

## References

- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.Completes`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.Extends`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.PartialWord`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.assigned`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.bestCompletion`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.best_completion_completes`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.best_completion_cut_count`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.cutCount`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.cut_count_add_run_count_parity`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.cut_count_le_maximum`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.extends_iff_length_and_lookup`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.firstTransformedSign`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.first_transformed_sign_eq_of_runs_eq`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.get_elem_opt_parity_transform`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.get_elem_opt_some`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.head_opt_eq_of_sublist_of_run_count_eq`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.length_eq`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.length_eq_of_completes`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.maximum_cut_nonempty_support`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.parityFull`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.paritySign`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.parityTransform`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.parity_full_involutive`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.parity_transform_extends`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.parity_transform_involutive`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.parity_transform_map_some`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.positionParity`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.runCount`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.run_count_mono_sublist`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.transformedAssigned`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.transformedRuns`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.transformed_assigned_eq_nil_iff`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.transformed_assigned_sublist`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion.transformed_runs_mono`
