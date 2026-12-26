# Equal excess budget decision separation

## Abstract

Equal excess budget decision separation

**Theorem 1.1 (Split closed coefficient channel cannot simulate joint).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/EqualExcessBudgetDecision.split_not_simulates_joint`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/EqualExcessBudgetDecision.split_not_simulates_joint` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On common nonempty latent subsets, a real-valued stochastic garbling cannot introduce labels outside its source observation. The closed split and joint kernels have support only on singleton and pair observations. A pair in both a two-site and three-site latent mask forces incompatible pair-retention factors.

**Theorem 1.2 (Joint closed coefficient channel cannot simulate split).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/EqualExcessBudgetDecision.joint_not_simulates_split`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/EqualExcessBudgetDecision.joint_not_simulates_split` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On a two-site latent mask, the reverse real-valued garbling would require a stochastic pair-to-pair probability strictly exceeding one.

**Theorem 1.3 (Actual frozen coefficient witness of incompatible pair factors).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/EqualExcessBudgetDecision.actual_physical_pair_garbling_obstruction`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/EqualExcessBudgetDecision.actual_physical_pair_garbling_obstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual protected fixed-excess inventory coefficients at two and three true through sites reproduce the two incompatible split-to-joint pair-retention factors. The split term uses the product of two excess-one site likelihoods with the two possible distinct-site orders. Full attachment of both closed channels to the literal grouped observation laws is separately written.

## References

- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/EqualExcessBudgetDecision.actual_physical_pair_garbling_obstruction`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/EqualExcessBudgetDecision.joint_not_simulates_split`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/EqualExcessBudgetDecision.split_not_simulates_joint`
- Dependency: [D5/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationRank](MarkObservationRank.md)
