# Half fidelity under native Hurwitz words

## Abstract

Native Hurwitz words and the exact error of a data-only half-fidelity gate.

**Theorem 1.1 (The smallest worst-case error is one quarter).**

$$\operatorname{minimumWorstCaseError}\left(\right) = \frac{1}{4}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/NativeHurwitzMinimax.native_minimax` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The input 1 forces error at least 1/4 for every word. On every nonzero rational quaternion, one-sided multiplication by a half-real Hurwitz unit has fidelity 1/4 and hence attains that error.

**Theorem 1.2 (Exactly the one-sided half-real operators attain the optimum).**

Lean statement: `D5/S3/Quantum/AURICOmega/NativeHurwitzMinimax.optimal_native_operators`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/NativeHurwitzMinimax.optimal_native_operators` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The representatives are the sixteen left multipliers and sixteen conjugate right multipliers by the signed Hurwitz units with scalar part ±1/2.

**Theorem 1.3 (Each of the 32 optimal signed operators takes two instructions).**

Lean statement: `D5/S3/Quantum/AURICOmega/NativeHurwitzMinimax.optimal_native_length_two`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/NativeHurwitzMinimax.optimal_native_length_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two native instructions realize every representative. Comparing the images of the four quaternion basis vectors excludes all zero- and one-instruction realizations.

**Theorem 1.4 (Two noncentral factors give supremal error one half).**

Lean statement: `D5/S3/Quantum/AURICOmega/NativeHurwitzMinimax.noncentral_error_isLUB`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/NativeHurwitzMinimax.noncentral_error_isLUB` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For noncentral factors, rational probes on an affine line straddle a real zero of the signed overlap. Density of rational parameters lets the fidelity approach zero. The norm estimate bounds the error above by one half.

**Theorem 1.5 (Overall sign gives sixteen projective classes).**

Lean statement: `D5/S3/Quantum/AURICOmega/NativeHurwitzMinimax.projective_operator_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/NativeHurwitzMinimax.projective_operator_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two signed representatives have the same class exactly when their actions agree on every quaternion up to a single overall sign.

[Book source in English](https://books.trureturing.org/omega-unification/en/appendix-g-prototile-observer-readouts.html#mirror-arc-qomega-native-half-gap) · [Book source in Chinese](https://books.trureturing.org/omega-unification/zh/appendix-g-prototile-observer-readouts.html#mirror-arc-qomega-native-half-gap) · [Original derivation](https://github.com/the-omega-institute/trureturing-books/issues/6142#issuecomment-7407651273)

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/NativeHurwitzMinimax.native_minimax`
- Truth anchor: `D5/S3/Quantum/AURICOmega/NativeHurwitzMinimax.noncentral_error_isLUB`
- Truth anchor: `D5/S3/Quantum/AURICOmega/NativeHurwitzMinimax.optimal_native_length_two`
- Truth anchor: `D5/S3/Quantum/AURICOmega/NativeHurwitzMinimax.optimal_native_operators`
- Truth anchor: `D5/S3/Quantum/AURICOmega/NativeHurwitzMinimax.projective_operator_iff`
- Dependency: [D5/S3/Quantum/AURICOmega/HurwitzGateRelation](HurwitzGateRelation.md)
