# The orbit action on five-letter permutation families

## Abstract

Relabelling and simultaneous reversal form the orbit action used to transport anchored certificate targets.

A UlamAnticodeFiveCertificate.Family is a finite set of permutations of Fin 5. In UlamAnticodeFiveCertificate.image labels rev F, the same label permutation acts on the values of every member of F. When rev is true the action also reverses the positions in every member. UlamAnticodeFiveCertificate.SameOrbit F G means that some label permutation and reversal flag send F to G.

**Theorem 1.1 (Identity action).**

Lean statement: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveOrbitAction.image_id`

*Proof.* Machine-checked in Lean as `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveOrbitAction.image_id` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

D5.S0.Certificates.Combinatorics.UlamAnticodeFiveOrbitAction.image_id has type ∀ F : UlamAnticodeFiveCertificate.Family, UlamAnticodeFiveCertificate.image (Equiv.refl (Fin 5)) false F = F.

**Theorem 1.2 (Composition of actions).**

Lean statement: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveOrbitAction.image_comp`

*Proof.* Machine-checked in Lean as `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveOrbitAction.image_comp` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

D5.S0.Certificates.Combinatorics.UlamAnticodeFiveOrbitAction.image_comp has type, for first and second : UlamAnticodeFiveCertificate.Permutation, r and s : Bool, and F : UlamAnticodeFiveCertificate.Family, image second s (image first r F) = image (first.trans second) (Bool.xor r s) F. The value action composes in the written order and the two position reversals combine by exclusive-or.

**Theorem 1.3 (Inverse action).**

Lean statement: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveOrbitAction.image_inverse`

*Proof.* Machine-checked in Lean as `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveOrbitAction.image_inverse` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

D5.S0.Certificates.Combinatorics.UlamAnticodeFiveOrbitAction.image_inverse has type ∀ labels : UlamAnticodeFiveCertificate.Permutation, ∀ rev : Bool, ∀ F : UlamAnticodeFiveCertificate.Family, image labels.symm rev (image labels rev F) = F.

**Theorem 1.4 (Orbit symmetry).**

Lean statement: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveOrbitAction.sameOrbit_symm`

*Proof.* Machine-checked in Lean as `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveOrbitAction.sameOrbit_symm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

D5.S0.Certificates.Combinatorics.UlamAnticodeFiveOrbitAction.sameOrbit_symm has type, for F,G : UlamAnticodeFiveCertificate.Family, UlamAnticodeFiveCertificate.SameOrbit F G → UlamAnticodeFiveCertificate.SameOrbit G F.

**Theorem 1.5 (Orbit transitivity).**

Lean statement: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveOrbitAction.sameOrbit_trans`

*Proof.* Machine-checked in Lean as `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveOrbitAction.sameOrbit_trans` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

D5.S0.Certificates.Combinatorics.UlamAnticodeFiveOrbitAction.sameOrbit_trans has type, for F,G,H : UlamAnticodeFiveCertificate.Family, UlamAnticodeFiveCertificate.SameOrbit F G → UlamAnticodeFiveCertificate.SameOrbit G H → UlamAnticodeFiveCertificate.SameOrbit F H.

**Theorem 1.6 (The action read at word level).**

Lean statement: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveOrbitAction.wordFamily_relabel`

*Proof.* Machine-checked in Lean as `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveOrbitAction.wordFamily_relabel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

D5.S0.Certificates.Combinatorics.UlamAnticodeFiveOrbitAction.wordFamily_relabel holds for every label permutation and every family F. Taking the image with rev set to false and then mapping UlamAnticodeFiveClassification.wordEmbedding gives the same set of words as mapping wordEmbedding first and UlamAnticodeFive.relabel labels second. At each position the resulting letter is the label permutation applied to the original letter.

**Definition 1.7 (Target membership as an orbit-existence premise).**

Lean statement: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveOrbitAction.TargetOrbitBridge`

*Formalization.* `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveOrbitAction.TargetOrbitBridge` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

D5.S0.Certificates.Combinatorics.UlamAnticodeFiveOrbitAction.TargetOrbitBridge is a proposition about every F of type UlamAnticodeFiveCertificate.Family and every labels of type UlamAnticodeFiveCertificate.Permutation. If UlamAnticodeFiveClassification.anchoredRankFamily ((F.map UlamAnticodeFiveClassification.wordEmbedding).map (UlamAnticodeFive.relabel labels)) belongs to UlamAnticodeFiveCertificate.targets, there is an index i in Fin 3 with UlamAnticodeFiveCertificate.SameOrbit F (UlamAnticodeFiveCertificate.representative i).

**Theorem 1.8 (A maximum family has an orbit representative).**

Lean statement: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveOrbitAction.exists_orbit_of_maximum`

*Proof.* Machine-checked in Lean as `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveOrbitAction.exists_orbit_of_maximum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

D5.S0.Certificates.Combinatorics.UlamAnticodeFiveOrbitAction.exists_orbit_of_maximum assumes UlamAnticodeFiveCertificate.WordBinding and TargetOrbitBridge. For any admissible family F of cardinality eighteen, it gives an index i in Fin 3 with SameOrbit F (representative i). The theorem UlamAnticodeFiveClassification.anchored_target_of_admissible finds a relabelling that reaches a target, and TargetOrbitBridge gives the orbit relation for F.

**Definition 1.9 (The separation predicate).**

Lean statement: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveOrbitAction.RepresentativeSeparation`

*Formalization.* `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveOrbitAction.RepresentativeSeparation` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

D5.S0.Certificates.Combinatorics.UlamAnticodeFiveOrbitAction.RepresentativeSeparation is a proposition about indices i and j in Fin 3 with i < j. For every label permutation and either reversal flag, the image of representative i differs from representative j.

**Theorem 1.10 (Uniqueness after transport and separation).**

Lean statement: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveOrbitAction.unique_representative_of_maximum`

*Proof.* Machine-checked in Lean as `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveOrbitAction.unique_representative_of_maximum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

D5.S0.Certificates.Combinatorics.UlamAnticodeFiveOrbitAction.unique_representative_of_maximum assumes UlamAnticodeFiveCertificate.WordBinding, TargetOrbitBridge and RepresentativeSeparation. For any admissible family F of cardinality eighteen, it gives a unique index i in Fin 3 with SameOrbit F (representative i). If a second index also represented F, the two orbit relations would give an action from the representative with the smaller index to the one with the larger index, contradicting separation.

**Theorem 1.11 (Assembling the classification result).**

Lean statement: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveOrbitAction.result_of_orbit_bridge`

*Proof.* Machine-checked in Lean as `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveOrbitAction.result_of_orbit_bridge` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

D5.S0.Certificates.Combinatorics.UlamAnticodeFiveOrbitAction.result_of_orbit_bridge takes UlamAnticodeFiveCertificate.WordBinding, TargetOrbitBridge, the hypothesis that representative i is admissible and has eighteen members for every i in Fin 3, and RepresentativeSeparation. It proves UlamAnticodeFiveCertificate.Result. The cardinality bound for every admissible family comes from UlamAnticodeFiveClassification.upper_bound. The other two clauses give attainment by each representative and the unique representative index for each admissible family of size eighteen.

## References

- Truth anchor: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveOrbitAction.RepresentativeSeparation`
- Truth anchor: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveOrbitAction.TargetOrbitBridge`
- Truth anchor: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveOrbitAction.exists_orbit_of_maximum`
- Truth anchor: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveOrbitAction.image_comp`
- Truth anchor: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveOrbitAction.image_id`
- Truth anchor: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveOrbitAction.image_inverse`
- Truth anchor: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveOrbitAction.result_of_orbit_bridge`
- Truth anchor: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveOrbitAction.sameOrbit_symm`
- Truth anchor: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveOrbitAction.sameOrbit_trans`
- Truth anchor: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveOrbitAction.unique_representative_of_maximum`
- Truth anchor: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveOrbitAction.wordFamily_relabel`
- Dependency: [D5/S0/Certificates/Combinatorics/UlamAnticodeFiveClassification](UlamAnticodeFiveClassification.md)
