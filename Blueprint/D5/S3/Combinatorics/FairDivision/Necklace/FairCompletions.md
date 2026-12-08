# Fair completions and same-colour exchanges

## Abstract

Colour quotas characterize feasibility, and same-colour exchanges connect every fibre of fair completions.

When each colour has even cardinality, a partial assignment can be completed fairly exactly when neither sign is prescribed more than half of any colour.

If two fair completions disagree on a bead, fairness supplies an opposite disagreement of the same colour. Both disagreements are at unassigned positions. Swapping them reduces the symmetric difference and stays within the completion graph.

**Definition 1.1 (Assignment).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/FairCompletions.Assignment`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/FairCompletions.Assignment` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

The finite set of positions assigned the positive sign.

**Definition 1.2 (Partial).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/FairCompletions.Partial`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/FairCompletions.Partial` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

An optional Boolean sign for each bead position.

**Definition 1.3 (Fibre).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/FairCompletions.fibre`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/FairCompletions.fibre` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

The set of all positions of a given colour.

**Definition 1.4 (Plus in).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/FairCompletions.plusIn`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/FairCompletions.plusIn` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

The positive positions of a given colour.

**Definition 1.5 (Fixed).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/FairCompletions.fixed`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/FairCompletions.fixed` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

The positions of the specified colour prescribed the specified sign.

**Definition 1.6 (Fair).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/FairCompletions.Fair`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/FairCompletions.Fair` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

Within each colour, the positive and negative position counts agree.

**Definition 1.7 (Extends).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/FairCompletions.Extends`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/FairCompletions.Extends` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

The full assignment respects all the prescribed positive and negative positions.

**Definition 1.8 (No overfill).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/FairCompletions.NoOverfill`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/FairCompletions.NoOverfill` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

For every colour and sign, the prescribed count is at most half the fibre size using natural division.

**Definition 1.9 (Completion).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/FairCompletions.Completion`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/FairCompletions.Completion` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

A full assignment that is fair and extends the given partial assignment.

**Theorem 1.10 (Mem fibre).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/FairCompletions.mem_fibre`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FairDivision/Necklace/FairCompletions.mem_fibre` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

A position belongs to the fibre exactly when it has the chosen colour.

**Theorem 1.11 (Fair iff card plus eq half).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/FairCompletions.fair_iff_card_plus_eq_half`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FairDivision/Necklace/FairCompletions.fair_iff_card_plus_eq_half` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

Under even colour counts, fairness is equivalent to assigning half of each fibre to the positive side.

**Theorem 1.12 (Nonempty completion iff).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/FairCompletions.nonempty_completion_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FairDivision/Necklace/FairCompletions.nonempty_completion_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

Under even colour counts, the completion subtype is inhabited exactly when the partial assignment satisfies both sign quotas for each colour.

**Definition 1.13 (Exchange).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/FairCompletions.Exchange`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/FairCompletions.Exchange` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

Swap a positive and a negative unassigned position of the same colour.

**Definition 1.14 (Graph).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/FairCompletions.graph`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/FairCompletions.graph` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

The simple graph of fair completions under exchanges at unassigned positions.

**Theorem 1.15 (Reachable).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/FairCompletions.reachable`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FairDivision/Necklace/FairCompletions.reachable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

Any two fair completions are joined in the exchange graph.

**Definition 1.16 (Sign).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/FairCompletions.sign`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/FairCompletions.sign` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

Read the Boolean sign from membership in the positive set.

**Theorem 1.17 (Completes iff extends).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/FairCompletions.completes_iff_extends`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FairDivision/Necklace/FairCompletions.completes_iff_extends` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

Ordered sign lists complete exactly when the corresponding full assignment respects every prescribed sign.

**Theorem 1.18 (Completes iff exists assignment).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/FairCompletions.completes_iff_exists_assignment`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FairDivision/Necklace/FairCompletions.completes_iff_exists_assignment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

Every completing Boolean list is the ordered sign word of an extending full assignment, and conversely.

## References

- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/FairCompletions.Assignment`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/FairCompletions.Completion`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/FairCompletions.Exchange`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/FairCompletions.Extends`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/FairCompletions.Fair`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/FairCompletions.NoOverfill`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/FairCompletions.Partial`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/FairCompletions.completes_iff_exists_assignment`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/FairCompletions.completes_iff_extends`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/FairCompletions.fair_iff_card_plus_eq_half`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/FairCompletions.fibre`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/FairCompletions.fixed`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/FairCompletions.graph`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/FairCompletions.mem_fibre`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/FairCompletions.nonempty_completion_iff`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/FairCompletions.plusIn`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/FairCompletions.reachable`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/FairCompletions.sign`
- Dependency: [D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion](CutCompletion.md)
