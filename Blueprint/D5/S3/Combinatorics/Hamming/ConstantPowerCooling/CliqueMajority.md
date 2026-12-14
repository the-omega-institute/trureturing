# Majority in tight families of maximum cliques

## Abstract

Equality in Hajnal's clique lemma makes pairwise compatibility sufficient for gluing.

**Theorem 1.1 (Equality descends to every nonempty subfamily).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CliqueMajority.tight_clique_subfamily`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CliqueMajority.tight_clique_subfamily` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Adding a maximum clique increases the union by at least the loss from the common core. Hajnal's lower bound and equality for the final family force equality at every earlier step.

**Theorem 1.2 (Majority preserves maximum size).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CliqueMajority.tight_clique_majority`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CliqueMajority.tight_clique_majority` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take the vertices lying in at least two of three chosen cliques. Any two of these vertices share a clique. The union, majority and intersection sizes sum to three times the clique size, so equality for this triple makes the majority a maximum clique.

**Theorem 1.3 (Combining constraints on clique vertices).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CliqueMajority.tight_clique_pairwise_gluing`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CliqueMajority.tight_clique_pairwise_gluing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume the family contains every maximum clique in its union. If each subsystem of at most two constraints admits a clique whose vertices satisfy that subsystem, all constraints admit one such clique. Delete three distinct constraints in turn and take the majority of the three solutions. Each constraint holds on at least two solutions. This gives the gluing step of Research 23 without choosing a complement matching.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CliqueMajority.tight_clique_majority`
- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CliqueMajority.tight_clique_pairwise_gluing`
- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CliqueMajority.tight_clique_subfamily`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ForcedCoreProduct](ForcedCoreProduct.md)
