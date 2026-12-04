# A sharp small-noise coefficient from two reflection pairs

## Abstract

How large can the ratio of the input error to the square root of the joint error stay as the noise vanishes?

Draw two independent samples and apply one common fair reflection bit to their labels. Compare two such ordered pair laws in total variation, calling their distance δ. The input error d compares the original single-sample laws after choosing the better of the two global orientations.

**Theorem 1.1 (The leading inverse coefficient equals one).**

$$sharpLaw(W, observed(W))$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Conditioning/SharedWiringLeadingConstant.shared_wiring_leading_constant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every positive ε, every finite calibrated alphabet satisfies d ≤ (1+ε)√δ when δ ≤ ε². On a single four-label design, for every prescribed δ from zero through one quarter there are probability inputs with joint error exactly δ and input error exactly √δ. These two estimates identify the sharp uniform leading coefficient.

Partition the four labels into two pairs and let the wiring swap both pairs at once. Give each label base mass one quarter. Bias only the first pair in the first law and only the second pair in the second law, using the same bias t between zero and one quarter. Either global orientation gives input distance 2t. In the joint report the two imbalance squares live on disjoint two-by-two blocks. Their signed entries have magnitude t², so the joint variation distance is 4t². Choosing t equal to half the square root of the desired error gives every claimed value.

## References

- Truth anchor: `D5/S3/Observer/Conditioning/SharedWiringLeadingConstant.shared_wiring_leading_constant`
- Dependency: [D5/S3/Observer/Conditioning/SharedWiringStability](SharedWiringStability.md)
