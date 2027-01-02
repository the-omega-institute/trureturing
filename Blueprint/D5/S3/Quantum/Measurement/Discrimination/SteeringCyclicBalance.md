# Steering witness conversion to destructive measurement discrimination

## Abstract

Actual positive cyclic POVM balancing, exact classical/assisted scores, and perfect complete-MUB discrimination bound.

Datta–Biswas–Saha–Augusiak ask whether every steerable state improves destructive single-shot measurement discrimination and whether the perfect-discrimination advantage can grow without bound. The native source proves the literal finite matrix Born pairing, negative dummy dilution and cyclic translation, positive complete POVMs, exact scores against every density, and a uniform strict witness advantage. It also proves the actual perfect shifted-basis score and the selected Gram spectral cap implying the simultaneous classical complete-MUB estimate. The general convex separation and robustness dual optimization, interpretation of the assemblage as fixed-state Bob outcomes, standard prime-power MUB existence and asymptotic interpretation are in the separately reviewed written proof; no full native global resource supremum claim is made.

**Definition 1.1 (Born).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.born`

*Formalization.* `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.born` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Literal real Born pairing of an effect and a possibly subnormalized state.

**Theorem 1.2 (Born add).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.born_add`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.born_add` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Trace linearity in the effect argument.

**Theorem 1.3 (Born smul).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.born_smul`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.born_smul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Real scalar multiplication moves outside the Born pairing.

**Theorem 1.4 (Born sum).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.born_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.born_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact finite effect-sum Born linearity.

**Theorem 1.5 (Born sum right).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.born_sum_right`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.born_sum_right` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact finite assemblage-sum Born linearity.

**Theorem 1.6 (Born neg).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.born_neg`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.born_neg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The Born pairing of a negated effect is the negative paired value.

**Theorem 1.7 (Born zero left).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.born_zero_left`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.born_zero_left` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The zero effect gives zero Born probability.

**Theorem 1.8 (Born zero right).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.born_zero_right`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.born_zero_right` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The zero subnormalized state gives zero Born probability.

**Theorem 1.9 (Born one).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.born_one`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.born_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The identity effect reads the subnormalized trace.

**Theorem 1.10 (Born nonnegative).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.born_nonnegative`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.born_nonnegative` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Positive matrix effect and positive state give nonnegative real trace by PSD factorization and cyclic trace.

**Definition 1.11 (Witness sum).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.witnessSum`

*Formalization.* `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.witnessSum` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Positive sum of the original witness effects at one setting.

**Theorem 1.12 (Witness sum psd).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.witness_sum_psd`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.witness_sum_psd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The complete finite sum of original PSD witness matrices is PSD.

**Definition 1.13 (Balanced witness).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.balancedWitness`

*Formalization.* `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.balancedWitness` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Spread the negative witness-sum equally over every dummy label.

**Theorem 1.14 (Balanced original).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.balanced_original`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.balanced_original` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Original cyclic labels keep their literal witness effect.

**Theorem 1.15 (Balanced dummy).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.balanced_dummy`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.balanced_dummy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each dummy label receives its exact equal negative share of the witness sum.

**Theorem 1.16 (Balanced sum zero).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.balanced_sum_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.balanced_sum_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Dummy dilution enforces the required exact zero total witness matrix.

**Theorem 1.17 (Balanced shift psd).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.balanced_shift_psd`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.balanced_shift_psd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A positive scalar shift dominates the negative dummy effect and preserves positive original effects.

**Theorem 1.18 (Sum translate).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.sum_translate`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.sum_translate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Translation in the hidden-label group is a literal bijection of all labels.

**Theorem 1.19 (Sum translate right).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.sum_translate_right`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.sum_translate_right` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Right translation is a bijection of the entire finite additive label group.

**Definition 1.20 (Denominator).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.denominator`

*Formalization.* `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.denominator` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The common normalization of the measurement effects.

**Theorem 1.21 (Denominator positive).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.denominator_positive`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.denominator_positive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The product of both finite nonzero cardinalities and the strict positive scalar shift is positive.

**Definition 1.22 (Measurement effect).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.measurementEffect`

*Formalization.* `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.measurementEffect` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The actual destructive measurement associated with each hidden label x, returning a pair (y,j), not a subnormalized instrument.

**Theorem 1.23 (Measurement effect psd).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.measurement_effect_psd`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.measurement_effect_psd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The positive normalized effect follows from its shifted witness positivity.

**Theorem 1.24 (Measurement complete nested).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.measurement_complete_nested`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.measurement_complete_nested` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every hidden measurement has the same complete normalized outcome sum.

**Theorem 1.25 (Measurement complete).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.measurement_complete`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.measurement_complete` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact original POVM outcome-set normalization.

**Theorem 1.26 (Physical balanced measurement).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.physical_balanced_measurement`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.physical_balanced_measurement` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fully normalized positive matrix POVM for every hidden label.

**Definition 1.27 (Original max).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.originalMax`

*Formalization.* `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.originalMax` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Maximal original witness value at one setting for a fixed quantum state.

**Theorem 1.28 (Original max nonnegative).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.original_max_nonnegative`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.original_max_nonnegative` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At least one original label exists and all valid original expectation values are nonnegative.

**Theorem 1.29 (Balanced value le max).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.balanced_value_le_max`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.balanced_value_le_max` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Original values lie below their finite maximum and every dummy value is nonpositive.

**Theorem 1.30 (Balanced max exact).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.balanced_max_exact`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.balanced_max_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The negative dummy labels do not change the attained classical maximum.

**Definition 1.31 (Decoder value).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.decoderValue`

*Formalization.* `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.decoderValue` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Uniform hidden-label prior times the literal event Born probability.

**Definition 1.32 (Score factor).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.scoreFactor`

*Formalization.* `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.scoreFactor` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The inverse hidden cardinality times inverse measurement normalization is the common scalar factor.

**Theorem 1.33 (Score factor positive).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.score_factor_positive`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.score_factor_positive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual score factor is strictly positive.

**Theorem 1.34 (Decoder value expand).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.decoder_value_expand`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.decoder_value_expand` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The Born probability of each literal normalized measurement effect expands into its shifted witness value and scalar trace term.

**Theorem 1.35 (Classical outcome max).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.classical_outcome_max`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.classical_outcome_max` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact pointwise max-guess probability for every returned outcome, with translation surjectivity and literal negative-dummy suppression.

**Theorem 1.36 (Translated score factor).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.translated_score_factor`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.translated_score_factor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact cancellation of the q priori weight after summing q cyclic copies.

**Definition 1.37 (Classical score).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.classicalScore`

*Formalization.* `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.classicalScore` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Optimized classical decoder score for a fixed input density matrix.

**Theorem 1.38 (Classical score exact).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.classical_score_exact`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.classical_score_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact affine conversion of the classical optimized score at any input state (the subsequent maximization over all density matrices preserves it).

**Definition 1.39 (Witness score).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.witnessScore`

*Formalization.* `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.witnessScore` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Positive witness score of the actual Bob-produced assemblage, retaining only its original outcomes.

**Definition 1.40 (Shifted score).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.shiftedScore`

*Formalization.* `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.shiftedScore` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The doubled cyclic decoder uses the exactly relabelled Bob assemblage.

**Theorem 1.41 (Padded witness score).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.padded_witness_score`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.padded_witness_score` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The zero dummy assemblage entries make the balanced witness score exactly the original witness score.

**Theorem 1.42 (Assemblage trace sum).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.assemblage_trace_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.assemblage_trace_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact normalization of each conditional density sum.

**Theorem 1.43 (Shifted score exact).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.shifted_score_exact`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.shifted_score_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact score of the relabelled original Bob strategy, with literal destructive matrix effects, complete ensemble and uniform prior.

**Theorem 1.44 (Witness strict advantage).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.witness_strict_advantage`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.witness_strict_advantage` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A violated steering witness yields strictly larger actual assisted score than every possible input density (each with its optimal decoder).

**Theorem 1.45 (Classical uniform upper).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.classical_uniform_upper`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.classical_uniform_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A witness bound remains a single uniform bound on the actual optimized classical score over all single-system density matrices.

**Theorem 1.46 (Physical witness advantage).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.physical_witness_advantage`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.physical_witness_advantage` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Complete physical witness conversion: one normalized positive POVM per hidden label, uniform classical upper barrier, strict actual strategy gap.

**Theorem 1.47 (Diluted dummy bound).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.diluted_dummy_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.diluted_dummy_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Dilution of the negative dummy into h outcomes produces a proportionately smaller positive matrix shift from a common PSD witness-sum bound.

**Theorem 1.48 (Diluted ratio difference).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.diluted_ratio_difference`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.diluted_ratio_difference` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact quantitative error of the diluted positive-shift ratio.

**Theorem 1.49 (Diluted ratio error).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.diluted_ratio_error`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.diluted_ratio_error` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Uniform explicit approximation bound for the witness ratio; setting s=K/h gives the elementary vanishing error under increasing dummy dilution.

**Definition 1.50 (Perfect effect).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.perfectEffect`

*Formalization.* `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.perfectEffect` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Uniformly shifted actual basis measurements for perfect entangled discrimination, with no negative dummy effects needed.

**Theorem 1.51 (Perfect effect psd).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.perfect_effect_psd`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.perfect_effect_psd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Positive basis effects remain positive after scaling by the reciprocal number of settings.

**Theorem 1.52 (Perfect measurement complete).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.perfect_measurement_complete`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.perfect_measurement_complete` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Translation enumerates every original basis label exactly once, giving the sum of identity matrices and hence one complete POVM.

**Theorem 1.53 (Perfect entangled score).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.perfect_entangled_score`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.perfect_entangled_score` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Literal maximally-entangled conditional projectors give success one for the shifted basis family, without requiring any MUB overlap assumption.

**Definition 1.54 (Basis max).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.basisMax`

*Formalization.* `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.basisMax` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Classical maximization at one basis setting and fixed density matrix.

**Definition 1.55 (Perfect classical score).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.perfectClassicalScore`

*Formalization.* `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.perfectClassicalScore` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Sum the optimized cyclic decoder scores at all returned setting and shift labels.

**Theorem 1.56 (Perfect classical exact).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.perfect_classical_exact`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.perfect_classical_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The shifted family has exactly the original independent basis maxima, scaled by the reciprocal number of basis settings.

**Theorem 1.57 (Basis max selected sum).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.basis_max_selected_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.basis_max_selected_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Choose a finite maximizing label independently in each basis; Born linearity makes their sum an actual selected-frame score.

**Theorem 1.58 (Perfect classical upper).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.perfect_classical_upper`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.perfect_classical_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Selected-sum PSD domination yields the simultaneous classical score bound on all density matrices of the original perfect discrimination ensemble.

**Theorem 1.59 (Unit gram eigen bound).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.unit_gram_eigen_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.unit_gram_eigen_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual Gram row-sum estimate at any nonzero eigenvector. This is the elementary Gershgorin argument specialized to unit diagonal.

**Theorem 1.60 (Physical eigen to gram).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.physical_eigen_to_gram`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.physical_eigen_to_gram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Transfer a positive eigenvalue of the actual physical frame operator to the actual rectangular Gram operator, with a nonzero transported vector.

**Theorem 1.61 (Physical frame psd cap).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.physical_frame_psd_cap`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.physical_frame_psd_cap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual physical frame operator has the Gram row-sum upper spectral cap, expressed as a PSD difference.

**Definition 1.62 (Rank one).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.rankOne`

*Formalization.* `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.rankOne` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Literal rank-one outer product of a selected column.

**Definition 1.63 (Selected frame).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.selectedFrame`

*Formalization.* `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.selectedFrame` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The actual rectangular matrix with each selected rank-one basis column.

**Theorem 1.64 (Selected rankone frame).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.selected_rankone_frame`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.selected_rankone_frame` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual selected sum of rank-one projectors is the frame operator.

**Theorem 1.65 (Selected frame gram).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.selected_frame_gram`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.selected_frame_gram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each Gram entry is the literal inner product of the two selected columns.

**Theorem 1.66 (Selected overlap cap).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.selected_overlap_cap`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.selected_overlap_cap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every selected sum from a mutually overlapping rank-one basis family has the exact Gershgorin PSD cap.

**Theorem 1.67 (Perfect overlap classical bound).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.perfect_overlap_classical_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.perfect_overlap_classical_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All input densities satisfy the MUB classical upper bound for the actual perfect-discrimination ensemble, using only unit column norms and the pairwise basis overlap cap.

**Theorem 1.68 (Complete mub discrimination).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.complete_mub_discrimination`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.complete_mub_discrimination` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual complete rank-one MUB data produce normalized shifted measurements, perfect maximally-entangled score, and the simultaneous classical upper cap (1+sqrt(d))/(d+1) for every density matrix.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.assemblage_trace_sum`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.balancedWitness`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.balanced_dummy`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.balanced_max_exact`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.balanced_original`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.balanced_shift_psd`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.balanced_sum_zero`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.balanced_value_le_max`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.basisMax`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.basis_max_selected_sum`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.born`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.born_add`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.born_neg`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.born_nonnegative`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.born_one`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.born_smul`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.born_sum`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.born_sum_right`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.born_zero_left`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.born_zero_right`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.classicalScore`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.classical_outcome_max`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.classical_score_exact`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.classical_uniform_upper`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.complete_mub_discrimination`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.decoderValue`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.decoder_value_expand`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.denominator`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.denominator_positive`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.diluted_dummy_bound`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.diluted_ratio_difference`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.diluted_ratio_error`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.measurementEffect`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.measurement_complete`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.measurement_complete_nested`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.measurement_effect_psd`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.originalMax`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.original_max_nonnegative`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.padded_witness_score`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.perfectClassicalScore`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.perfectEffect`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.perfect_classical_exact`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.perfect_classical_upper`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.perfect_effect_psd`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.perfect_entangled_score`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.perfect_measurement_complete`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.perfect_overlap_classical_bound`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.physical_balanced_measurement`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.physical_eigen_to_gram`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.physical_frame_psd_cap`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.physical_witness_advantage`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.rankOne`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.scoreFactor`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.score_factor_positive`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.selectedFrame`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.selected_frame_gram`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.selected_overlap_cap`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.selected_rankone_frame`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.shiftedScore`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.shifted_score_exact`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.sum_translate`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.sum_translate_right`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.translated_score_factor`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.unit_gram_eigen_bound`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.witnessScore`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.witnessSum`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.witness_strict_advantage`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance.witness_sum_psd`
