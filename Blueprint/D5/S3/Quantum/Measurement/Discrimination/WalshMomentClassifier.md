# Even tests and hinge comparisons for literal weighted Walsh readouts

## Abstract

Even tests and hinge comparisons for literal weighted Walsh readouts

**Theorem 1.1 (Literal selected-minus-independent is a signed finite difference).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/WalshMomentClassifier.literal_gap_signed`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/WalshMomentClassifier.literal_gap_signed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Summing the selected pair and independent four choices on every actual sign word gives one alternating translate per site, including the two measured widths. Nothing is approximated or sampled in the theorem.

**Theorem 1.2 (Classify agreement on all even tests under positive widths).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/WalshMomentClassifier.all_even_tests_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/WalshMomentClassifier.all_even_tests_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume every site width and both measured widths are positive. The site list may be empty. The first possible signed moment has order two plus the number of site widths. In even length the corresponding coefficient is a nonzero factorial times the product of the widths. In odd length the first even coefficient gains one order and a factor of the center shift. When the length is odd and the shift vanishes, flipping the whole sign word cancels every even test.

**Theorem 1.3 (Equal second moments rule out one-sided strict hinge gain).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/WalshMomentClassifier.stop_first_zero_of_oneSided`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/WalshMomentClassifier.stop_first_zero_of_oneSided` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A fixed sign would make the squared stop-power primitive monotone between identical endpoints. It is therefore constant, and its derivative forces the first stop-power difference to vanish on the entire interval. The argument includes the knot endpoints.

**Theorem 1.4 (The hinge gap has both strict signs outside odd centered words).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/WalshMomentClassifier.full_literal_prior_classifier`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/WalshMomentClassifier.full_literal_prior_classifier` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the hinge difference vanished, raising the stop-power exponent transports zero to every higher moment, contradicting the explicit separating even power. An odd centered word ties at every threshold. For every other nonempty positive word and positive measured widths, thresholds from zero to the stated radius bound give each strict hinge ordering.

**Theorem 1.5 (Fixed label-independent stochastic postprocessing cannot improve any prior).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/WalshMomentClassifier.stochastic_bayes_monotone`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/WalshMomentClassifier.stochastic_bayes_monotone` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each output maximum is no larger than the sum of the input maxima weighted by their transition probabilities to that output. If the two binary prior curves cross, neither classical record can simulate the other by one stochastic map shared by both labels.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/WalshMomentClassifier.all_even_tests_iff`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/WalshMomentClassifier.full_literal_prior_classifier`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/WalshMomentClassifier.literal_gap_signed`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/WalshMomentClassifier.stochastic_bayes_monotone`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/WalshMomentClassifier.stop_first_zero_of_oneSided`
