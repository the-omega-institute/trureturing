# Complete prior comparison in the literal weighted commuting Walsh model

## Abstract

Complete prior comparison in the literal weighted commuting Walsh model

**Theorem 1.1 (Literal selected-minus-independent is a signed finite difference).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/WalshMomentClassifier.literal_gap_signed`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/WalshMomentClassifier.literal_gap_signed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Summing the selected pair and independent four choices on every actual sign word gives one alternating translate per site, including the two measured widths. Nothing is approximated or sampled in the theorem.

**Theorem 1.2 (All even tests agree exactly for odd centered words).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/WalshMomentClassifier.all_even_tests_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/WalshMomentClassifier.all_even_tests_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first possible signed moment has order two plus the number of site widths. In even length the corresponding coefficient is a nonzero factorial times the product of the widths. In odd length the first even coefficient gains one order and a factor of the center shift. When the length is odd and the shift vanishes, flipping the whole sign word cancels every even test.

**Theorem 1.3 (Equal second moments rule out one-sided strict hinge gain).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/WalshMomentClassifier.stop_first_zero_of_oneSided`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/WalshMomentClassifier.stop_first_zero_of_oneSided` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A fixed sign would make the squared stop-power primitive monotone between identical endpoints. It is therefore constant, and its derivative forces the first stop-power difference to vanish on the entire interval. The argument includes the knot endpoints.

**Theorem 1.4 (Every other positive weighted word has a strict comparison in both directions).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/WalshMomentClassifier.full_literal_prior_classifier`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/WalshMomentClassifier.full_literal_prior_classifier` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the hinge difference vanished, raising the stop-power exponent transports zero to every higher moment, contradicting the explicit separating even power. Therefore every nonexceptional word has thresholds in the actual radius interval giving each strict ordering. Scope: nonempty positive weighted words and commuting binary readout, not arbitrary noncommuting states or diamond embeddings.

**Theorem 1.5 (Each comparison threshold gives the exact paired binary Bayes score).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/WalshMomentClassifier.actual_prior_adapter`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/WalshMomentClassifier.actual_prior_adapter` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Divide the measured response by the common radius and use the matching prior bias. The score of the reliability pair is a common constant plus the literal hinge divided by twice the normalization.

**Theorem 1.6 (Fixed label-independent stochastic postprocessing cannot improve any prior).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/WalshMomentClassifier.stochastic_bayes_monotone`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/WalshMomentClassifier.stochastic_bayes_monotone` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each output maximum is no larger than the stochastic average of the input maxima. If the two binary prior curves cross, neither classical record can simulate the other by one stochastic map shared by both labels.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/WalshMomentClassifier.actual_prior_adapter`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/WalshMomentClassifier.all_even_tests_iff`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/WalshMomentClassifier.full_literal_prior_classifier`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/WalshMomentClassifier.literal_gap_signed`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/WalshMomentClassifier.stochastic_bayes_monotone`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/WalshMomentClassifier.stop_first_zero_of_oneSided`
