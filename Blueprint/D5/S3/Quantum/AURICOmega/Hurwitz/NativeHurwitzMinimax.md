# Half fidelity under native Hurwitz words

## Abstract

Native Hurwitz words and the exact error of a data-only half-fidelity gate.

**Theorem 1.1 (Rational half fidelity is excluded and the least worst-case error is one quarter).**

$$\operatorname{minimumWorstCaseError}\left(\right) = \frac{1}{4}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Hurwitz/NativeHurwitzMinimax.native_minimax` (`✓ std3`). ∎

*Citation.* Auric & Lexa (2026). *Omega Unification, Appendix G, the native Hurwitz half-fidelity gap*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/4ca80669d5468aafa967079991b507cf9a7ccad4/books/omega-unification/en/appendix-g-prototile-observer-readouts.md>.

*Commentary.*

Every data-only overlap quotient is rational, so its square differs from one half. The input 1 forces error at least 1/4 for every word. On every nonzero rational quaternion, one-sided multiplication by a half-real Hurwitz unit has fidelity 1/4 and hence attains that error.

**Theorem 1.2 (Exactly the one-sided half-real operators attain the optimum).**

Lean statement: `D5/S3/Quantum/AURICOmega/Hurwitz/NativeHurwitzMinimax.optimal_native_operators`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Hurwitz/NativeHurwitzMinimax.optimal_native_operators` (`✓ std3`). ∎

*Citation.* Auric & Lexa (2026). *Omega Unification, Appendix G, the native Hurwitz half-fidelity gap*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/4ca80669d5468aafa967079991b507cf9a7ccad4/books/omega-unification/en/appendix-g-prototile-observer-readouts.md>.

*Commentary.*

The representatives are the sixteen left multipliers and sixteen conjugate right multipliers by the signed Hurwitz units with scalar part ±1/2.

**Theorem 1.3 (The twelfth iterate of every native word is the identity).**

Lean statement: `D5/S3/Quantum/AURICOmega/Hurwitz/NativeHurwitzMinimax.native_word_twelfth`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Hurwitz/NativeHurwitzMinimax.native_word_twelfth` (`✓ std3`). ∎

*Citation.* Auric & Lexa (2026). *Omega Unification, Appendix G, the native Hurwitz half-fidelity gap*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/4ca80669d5468aafa967079991b507cf9a7ccad4/books/omega-unification/en/appendix-g-prototile-observer-readouts.md>.

*Commentary.*

The two Hurwitz factors have orders dividing twelve. Their left and right actions commute.

**Theorem 1.4 (The second iterate has nonzero signed overlap on some rational input).**

Lean statement: `D5/S3/Quantum/AURICOmega/Hurwitz/NativeHurwitzMinimax.native_word_second_nonorthogonal`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Hurwitz/NativeHurwitzMinimax.native_word_second_nonorthogonal` (`✓ std3`). ∎

*Citation.* Auric & Lexa (2026). *Omega Unification, Appendix G, the native Hurwitz half-fidelity gap*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/4ca80669d5468aafa967079991b507cf9a7ccad4/books/omega-unification/en/appendix-g-prototile-observer-readouts.md>.

*Commentary.*

If every second-iterate overlap vanished, polarization at the sum of one and its second image would force the fourth iterate to send one to minus one. Norm preservation and period twelve then give a contradiction.

**Theorem 1.5 (Each of the 32 optimal signed operators takes two instructions).**

Lean statement: `D5/S3/Quantum/AURICOmega/Hurwitz/NativeHurwitzMinimax.optimal_native_length_two`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Hurwitz/NativeHurwitzMinimax.optimal_native_length_two` (`✓ std3`). ∎

*Citation.* Auric & Lexa (2026). *Omega Unification, Appendix G, the native Hurwitz half-fidelity gap*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/4ca80669d5468aafa967079991b507cf9a7ccad4/books/omega-unification/en/appendix-g-prototile-observer-readouts.md>.

*Commentary.*

The target rotor signs construct a two-instruction realization. Evaluation at one excludes the empty word. For a single instruction, unit cancellation and evaluation at one and the first imaginary axis exclude a one-sided action.

**Theorem 1.6 (Two noncentral factors give supremal error one half).**

Lean statement: `D5/S3/Quantum/AURICOmega/Hurwitz/NativeHurwitzMinimax.noncentral_error_isLUB`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Hurwitz/NativeHurwitzMinimax.noncentral_error_isLUB` (`✓ std3`). ∎

*Citation.* Auric & Lexa (2026). *Omega Unification, Appendix G, the native Hurwitz half-fidelity gap*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/4ca80669d5468aafa967079991b507cf9a7ccad4/books/omega-unification/en/appendix-g-prototile-observer-readouts.md>.

*Commentary.*

For noncentral factors the real overlap interval contains zero. Rational quaternions are dense in the real quaternion space, so the fidelity approaches zero on rational inputs. Norm preservation bounds the error above by one half.

**Theorem 1.7 (Overall sign gives sixteen projective classes).**

Lean statement: `D5/S3/Quantum/AURICOmega/Hurwitz/NativeHurwitzMinimax.projective_operator_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Hurwitz/NativeHurwitzMinimax.projective_operator_iff` (`✓ std3`). ∎

*Citation.* Auric & Lexa (2026). *Omega Unification, Appendix G, the native Hurwitz half-fidelity gap*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/4ca80669d5468aafa967079991b507cf9a7ccad4/books/omega-unification/en/appendix-g-prototile-observer-readouts.md>.

*Commentary.*

Two signed representatives have the same class exactly when their actions agree on every quaternion up to a single overall sign.

[Book source in English](https://books.trureturing.org/omega-unification/en/appendix-g-prototile-observer-readouts.html#mirror-arc-qomega-native-half-gap) · [Book source in Chinese](https://books.trureturing.org/omega-unification/zh/appendix-g-prototile-observer-readouts.html#mirror-arc-qomega-native-half-gap) · [Original derivation](https://github.com/the-omega-institute/trureturing-books/issues/6142#issuecomment-7407651273)

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Hurwitz/NativeHurwitzMinimax.native_minimax`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Hurwitz/NativeHurwitzMinimax.native_word_second_nonorthogonal`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Hurwitz/NativeHurwitzMinimax.native_word_twelfth`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Hurwitz/NativeHurwitzMinimax.noncentral_error_isLUB`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Hurwitz/NativeHurwitzMinimax.optimal_native_length_two`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Hurwitz/NativeHurwitzMinimax.optimal_native_operators`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Hurwitz/NativeHurwitzMinimax.projective_operator_iff`
- Dependency: [D5/S3/Quantum/AURICOmega/Hurwitz/NativeHurwitzRealOverlap](NativeHurwitzRealOverlap.md)
- Dependency: [D5/S3/Quantum/AURICOmega/HurwitzGateRelation](../HurwitzGateRelation.md)
