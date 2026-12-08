# A fair flip walk to the complementary bisection

## Abstract

An open necklace with even colour multiplicities has a walk to the complementary fair bisection within k+1 cuts.

Write n for the number of beads and k for the number of colours. When n ≤ k+2 all completions are within the cut budget. Same-colour exchanges connect the fair completions of the empty partial assignment.

For n > k+2 set q = n−k−2. Under the assumption that no component is fixed by complementation, choose opposite signs on each pair of complementary components. If some full completion exceeds k+1 cuts, the exact maximum-cut identity and its attaining completion put the transformed run count in the first magnitude range 1 through q. The sign is the first transformed sign.

If every full completion is within budget and one sign exceeds its quota in some colour, use the least such colour and its overfilled sign in the next k magnitudes. In the remaining case choose a fair completion. All fair completions of that partial word lie in one bounded component, whose chosen sign supplies magnitude q+k+1 = n−1.

This labelling is odd. Equal labels in magnitude on comparable words force equal signs within each range, by the first transformed sign rule, persistence of overfill, or the common completion component. The octahedral Tucker lemma gives a complementary comparable pair. Thus a component is fixed by complementation.

**Definition 1.1 (Cuts).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/NecklaceFlipWalk.cuts`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/NecklaceFlipWalk.cuts` (`✓ std3`).

*Citation.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

Read the assignment in bead order and count changes between consecutive signs.

**Definition 1.2 (Bisection).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/NecklaceFlipWalk.Bisection`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/NecklaceFlipWalk.Bisection` (`✓ std3`).

*Citation.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

An ordered fair assignment within the chosen cut budget.

**Definition 1.3 (Flip graph).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/NecklaceFlipWalk.flipGraph`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/NecklaceFlipWalk.flipGraph` (`✓ std3`).

*Citation.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

Connect bounded fair bisections by exchanging two opposite signs of the same colour at any two positions.

**Theorem 1.4 (Flip graph adj iff).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/NecklaceFlipWalk.flip_graph_adj_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FairDivision/Necklace/NecklaceFlipWalk.flip_graph_adj_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

An edge is exactly the removal of a positive bead and insertion of a negative bead of the same colour into the positive set.

**Theorem 1.5 (Cuts compl).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/NecklaceFlipWalk.cuts_compl`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FairDivision/Necklace/NecklaceFlipWalk.cuts_compl` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

Exchanging the shares preserves the cut count.

**Theorem 1.6 (Fair compl).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/NecklaceFlipWalk.fair_compl`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FairDivision/Necklace/NecklaceFlipWalk.fair_compl` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

Exchanging the shares preserves equality of both side counts in each colour.

**Definition 1.7 (Complement).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/NecklaceFlipWalk.complement`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/NecklaceFlipWalk.complement` (`✓ std3`).

*Citation.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

Exchange the positive and negative shares of a bounded fair bisection.

**Theorem 1.8 (Complement complement).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/NecklaceFlipWalk.complement_complement`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FairDivision/Necklace/NecklaceFlipWalk.complement_complement` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

Exchanging the shares twice recovers the bisection.

**Definition 1.9 (Complement iso).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/NecklaceFlipWalk.complementIso`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/NecklaceFlipWalk.complementIso` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

Share exchange is an automorphism of the fair flip graph.

**Theorem 1.10 (Small necklace).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/NecklaceFlipWalk.small_necklace`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FairDivision/Necklace/NecklaceFlipWalk.small_necklace` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

Under even colour counts, a necklace of at most k+2 beads has a walk from a fair bisection to its complement in the graph with budget k+1. The empty necklace permits a walk of length zero.

**Definition 1.11 (Positional).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/NecklaceFlipWalk.positional`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/NecklaceFlipWalk.positional` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

Read a consistent signed set as an optional sign at each bead position.

**Theorem 1.12 (Positional eq some).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/NecklaceFlipWalk.positional_eq_some`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FairDivision/Necklace/NecklaceFlipWalk.positional_eq_some` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

The positional readout specifies a sign exactly when the signed pair belongs to the word.

**Definition 1.13 (Positional word).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/NecklaceFlipWalk.positionalWord`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/NecklaceFlipWalk.positionalWord` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

Read the positional partial assignment as a list in bead order.

**Theorem 1.14 (Fair flip walk to the complementary bisection).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/NecklaceFlipWalk.exists_fair_flip_walk`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FairDivision/Necklace/NecklaceFlipWalk.exists_fair_flip_walk` (`✓ std3`). ∎

*Resolves.* `Problems/alon-grabarz-grytczuk-wieclawska-2026-conjecture-4-13` (proved) by `D5/S3/Combinatorics/FairDivision/Necklace/NecklaceFlipWalk.exists_fair_flip_walk`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"alon-grabarz-grytczuk-wieclawska-2026-conjecture-4-13","declaration_gid":"D5/S3/Combinatorics/FairDivision/Necklace/NecklaceFlipWalk.exists_fair_flip_walk","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

For any colour map from Fin n to Fin k with even fibre sizes, some vertex of the fair flip graph with cut budget k+1 has a walk to its complement. The walk may flip the same bead more than once. This is Conjecture 4.13 of arXiv:2612.09956v1, §4.7, p. 16.

## References

- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/NecklaceFlipWalk.Bisection`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/NecklaceFlipWalk.complement`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/NecklaceFlipWalk.complementIso`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/NecklaceFlipWalk.complement_complement`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/NecklaceFlipWalk.cuts`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/NecklaceFlipWalk.cuts_compl`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/NecklaceFlipWalk.exists_fair_flip_walk`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/NecklaceFlipWalk.fair_compl`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/NecklaceFlipWalk.flipGraph`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/NecklaceFlipWalk.flip_graph_adj_iff`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/NecklaceFlipWalk.positional`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/NecklaceFlipWalk.positionalWord`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/NecklaceFlipWalk.positional_eq_some`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/NecklaceFlipWalk.small_necklace`
- Dependency: [D5/S3/Combinatorics/FairDivision/Necklace/FairCompletions](FairCompletions.md)
- Dependency: [D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker](OctahedralTucker.md)
