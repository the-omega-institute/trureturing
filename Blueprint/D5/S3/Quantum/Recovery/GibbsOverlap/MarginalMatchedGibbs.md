# Marginal-matched Gibbs states and ordinary Petz recovery

## Abstract

The exact finite conditional entropy minimum and ordinary Petz return at a matched marginal.

The two classical flags belong to the traced-out system. The retained matrices may be noncommuting. The construction takes a Hermitian field satisfying the exact marginal equation as input. Existence of a field for a prescribed family of marginals, and an instance with strict fidelity separation, are separate results.

**Definition 1.1 (Reference flag blocks).**

Lean statement: `D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.referenceBlocks`

*Formalization.* `D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.referenceBlocks` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The rare block is tS and the common block is Q − tS.

**Definition 1.2 (Gibbs flag blocks).**

Lean statement: `D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.gibbsBlocks`

*Formalization.* `D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.gibbsBlocks` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The rare and common blocks are t exp(log S + H) and exp(log(Q − tS) + H).

**Definition 1.3 (Exact marginal matching data).**

Lean statement: `D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.MatchingData`

*Formalization.* `D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.MatchingData` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Take faithful retained densities P and Q, positive definite S and Q − tS, positive t, and a Hermitian H for which the two Gibbs blocks sum to P.

**Definition 1.4 (Physical reference density).**

Lean statement: `D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.referenceState`

*Formalization.* `D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.referenceState` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Assemble the two reference blocks in the joint retained and flag space.

**Definition 1.5 (Physical matched Gibbs density).**

Lean statement: `D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.gibbsState`

*Formalization.* `D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.gibbsState` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Assemble the two Gibbs blocks in the same joint space. The matching equation and the normalization of P give trace one.

**Definition 1.6 (Retained density).**

Lean statement: `D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.retainedState`

*Formalization.* `D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.retainedState` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Take the right partial trace of the joint density.

**Definition 1.7 (Physical conditional entropy loss).**

Lean statement: `D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.entropyLoss`

*Formalization.* `D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.entropyLoss` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Subtract the finite trace-log relative entropy of the retained densities from the corresponding joint quantity.

**Theorem 1.8 (Faithful joint states with exact marginals).**

Lean statement: `D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.faithful_matched_states`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.faithful_matched_states` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The reference and Gibbs joint densities are positive definite. Their retained partial traces are Q and P, respectively.

**Theorem 1.9 (One additive field on both flags).**

Lean statement: `D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.log_stationarity`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.log_stationarity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The logarithm of the Gibbs joint matrix equals the logarithm of the reference plus H tensored with the flag identity.

**Theorem 1.10 (Exact entropy decomposition on the marginal constraint).**

Lean statement: `D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.entropy_loss_identity`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.entropy_loss_identity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any joint density of retained marginal P, the loss is its relative entropy to the Gibbs density plus Re Tr(P(H − (log P − log Q))). The identity also holds in additive form for support-aware relative entropy, with all three terms finite. The trial can be singular or have coherence across flags.

**Theorem 1.11 (The value at the Gibbs density).**

Lean statement: `D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.minimum_value`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.minimum_value` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The Gibbs density attains the marginal pressure Re Tr(P(H − (log P − log Q))).

**Theorem 1.12 (The Gibbs density uniquely minimizes the loss).**

Lean statement: `D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.exact_marginal_minimum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.exact_marginal_minimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every feasible trial, the loss gap is its finite relative entropy to the Gibbs density and is at least half the squared Hilbert–Schmidt norm of the matrix difference. Equality of the losses holds exactly at the Gibbs density.

**Definition 1.13 (Recovered block coefficient).**

Lean statement: `D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.rareRecovery`

*Formalization.* `D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.rareRecovery` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

With K = Q raised to the power −1/2, sandwich KPK between the square roots of S.

**Definition 1.14 (Ordinary Petz flag blocks).**

Lean statement: `D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.recoveryBlocks`

*Formalization.* `D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.recoveryBlocks` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The rare block is t times the recovered coefficient for S. The common block is the same sandwich with Q − tS in place of S.

**Theorem 1.15 (Actual ordinary Petz on the Gibbs marginal).**

Lean statement: `D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.ordinary_petz_eq_blocks`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.ordinary_petz_eq_blocks` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Ordinary partial-trace Petz for the physical reference, evaluated on the true Gibbs marginal, equals the joint matrix of the two recovered blocks.

**Theorem 1.16 (The physical Petz return is faithful and trace one).**

Lean statement: `D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.ordinary_petz_faithful_density`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.ordinary_petz_faithful_density` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Congruence gives positive definite blocks. Their traces combine to Tr(P) using KQK = I.

**Theorem 1.17 (Exact rare environment populations).**

Lean statement: `D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.physical_rare_flag_weights`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.physical_rare_flag_weights` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The rare environment probabilities of ordinary Petz and the Gibbs state are tr and tg, with r = Re Tr(PKSK) and g = Re Tr(exp(log S + H)). Their difference is t(r − g).

**Theorem 1.18 (Root fidelity of the two physical flag blocks).**

Lean statement: `D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.physical_fidelity_blocks`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.physical_fidelity_blocks` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Root fidelity between the matched Gibbs state and the ordinary Petz return is the sum of the two aligned block root fidelities.

**Theorem 1.19 (Criterion for strict fidelity separation).**

Lean statement: `D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.finite_fidelity_deficit_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.finite_fidelity_deficit_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For b equal to the attained constrained loss and any real c, physical root fidelity is below exp(−cb/2) exactly when the sum of the block trace deficits exceeds 2(1 − exp(−cb/2)). Each block deficit is the sum of its two traces minus twice its root fidelity.

**Theorem 1.20 (Exact rare coefficient and common-block deficit).**

Lean statement: `D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.finite_fidelity_coefficient_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.finite_fidelity_coefficient_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In the finite separation criterion, the rare contribution equals t[Re Tr(W) + Re Tr(Y) − 2F_root(W,Y)], where W = exp(log S + H) and Y is the rare Petz coefficient. The common-block deficit enters at its actual finite value.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.MatchingData`
- Truth anchor: `D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.entropyLoss`
- Truth anchor: `D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.entropy_loss_identity`
- Truth anchor: `D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.exact_marginal_minimum`
- Truth anchor: `D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.faithful_matched_states`
- Truth anchor: `D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.finite_fidelity_coefficient_iff`
- Truth anchor: `D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.finite_fidelity_deficit_iff`
- Truth anchor: `D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.gibbsBlocks`
- Truth anchor: `D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.gibbsState`
- Truth anchor: `D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.log_stationarity`
- Truth anchor: `D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.minimum_value`
- Truth anchor: `D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.ordinary_petz_eq_blocks`
- Truth anchor: `D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.ordinary_petz_faithful_density`
- Truth anchor: `D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.physical_fidelity_blocks`
- Truth anchor: `D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.physical_rare_flag_weights`
- Truth anchor: `D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.rareRecovery`
- Truth anchor: `D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.recoveryBlocks`
- Truth anchor: `D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.referenceBlocks`
- Truth anchor: `D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.referenceState`
- Truth anchor: `D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.retainedState`
- Dependency: [D5/S3/Quantum/CommutingMidpoint/Fidelity](../../CommutingMidpoint/Fidelity.md)
- Dependency: [D5/S3/Quantum/Decoherence/ExactQubitBathErasure](../../Decoherence/ExactQubitBathErasure.md)
- Dependency: [D5/S3/Quantum/Divergence/LegacyRelativeEntropyBoundary](../../Divergence/LegacyRelativeEntropyBoundary.md)
- Dependency: [D5/S3/Quantum/Divergence/SpectralCeilingRelativeEntropy](../../Divergence/SpectralCeilingRelativeEntropy.md)
- Dependency: [D5/S3/Quantum/Recovery/BKMFlagRefinementPetz](../BKMFlagRefinementPetz.md)
- Dependency: [D5/S3/Quantum/Schatten/Partition](../../Schatten/Partition.md)
