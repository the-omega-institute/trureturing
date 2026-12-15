# Sharp bounds for every first native preparation

## Abstract

Sharp bounds for every first native preparation.

**Theorem 1.1 (The 48-correct bound holds after any first native input).**

Lean statement: `D5/S3/Quantum/AURICOmega/ProjectiveDepth/NativeGateProbe/PolicyTransport.any_first_correct_guesses_le`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/ProjectiveDepth/NativeGateProbe/PolicyTransport.any_first_correct_guesses_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* loning (2026). *Sharp native probe costs for bilateral Hurwitz gates*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/6142#issuecomment-7437830448>.

*Commentary.*

The first-input equivalences preserve the count of addresses for which a deterministic guess is correct.

**Theorem 1.2 (One native reading always leaves a collision).**

Lean statement: `D5/S3/Quantum/AURICOmega/ProjectiveDepth/NativeGateProbe/PolicyTransport.any_first_needs_two`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/ProjectiveDepth/NativeGateProbe/PolicyTransport.any_first_needs_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* loning (2026). *Sharp native probe costs for bilateral Hurwitz gates*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/6142#issuecomment-7437830448>.

*Commentary.*

For every first preparation and every fixed address there is another address with the same endpoint.

**Theorem 1.3 (Some address needs a third reading and the total is at least 160).**

Lean statement: `D5/S3/Quantum/AURICOmega/ProjectiveDepth/NativeGateProbe/PolicyTransport.any_first_worst_and_total`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/ProjectiveDepth/NativeGateProbe/PolicyTransport.any_first_worst_and_total` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* loning (2026). *Sharp native probe costs for bilateral Hurwitz gates*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/6142#issuecomment-7437830448>.

*Commentary.*

The lower bounds apply to every deterministic adaptive second policy. The inverse change of frame carries an attaining identity-frame policy to an attaining policy for the selected first preparation.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/ProjectiveDepth/NativeGateProbe/PolicyTransport.any_first_correct_guesses_le`
- Truth anchor: `D5/S3/Quantum/AURICOmega/ProjectiveDepth/NativeGateProbe/PolicyTransport.any_first_needs_two`
- Truth anchor: `D5/S3/Quantum/AURICOmega/ProjectiveDepth/NativeGateProbe/PolicyTransport.any_first_worst_and_total`
- Dependency: [D5/S3/Quantum/AURICOmega/ProjectiveDepth/NativeGateProbe/AdaptiveCost](AdaptiveCost.md)
- Dependency: [D5/S3/Quantum/AURICOmega/ProjectiveDepth/NativeGateProbe/Frame](Frame.md)
