# Simultaneous frame changes for signed marked Klein pairs

## Abstract

A single even frame normalizes a signed Klein pair. In normal form the frame parity determines whether the projective horizontal label is inverted.

The vertical gate A(x,y) sends q to x q⁻¹ y⁻¹, and the horizontal gate B(u,v) sends q to u q v⁻¹. A frame conjugates the two gates together, keeping their order as the marked generators. A signed solution satisfies A B A⁻¹ B = id on the real unit quaternions. The normal forms below give frame criteria for the signed part of formalization request https://github.com/the-omega-institute/trureturing-requests/issues/1492.

**Theorem 1.1 (Normalization by one even frame).**

Lean statement: `D5/S3/Quantum/AURICOmega/Klein64SignedNormalFrames.normalize_loop`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64SignedNormalFrames.normalize_loop` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Conjugating both gates by B(1,x) gives the throat A(1,xy) and the horizontal gate B(u,xvx⁻¹). The signed loop holds exactly when h = xy commutes with u and xvx⁻¹ = εu⁻¹ for a sign ε ∈ {1, −1}. Thus the normalized pair has the form (A(1,h), B(u,εu⁻¹)).

The word criterion gives the commutation and right-factor conditions. The two operator identities follow by composing the gates and their inverses on an arbitrary unit input. When the original factors are native Hurwitz units, the same frame B(1,x) is native.

**Theorem 1.2 (Simultaneous conjugacy by an even frame).**

Lean statement: `D5/S3/Quantum/AURICOmega/Klein64SignedNormalFrames.normal_even_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64SignedNormalFrames.normal_even_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let the source normal pair have labels h, u and horizontal sign ε, and let the target have labels h′, u′ and sign ε′. Conjugation by B(a,b) sends the source pair to the target exactly when b = ±a, h′ = aha⁻¹, u′ = ±aua⁻¹, and ε′ = ε. The throat equality uses the signed label h′. The horizontal label u′ is identified with −u′ because changing both factors of B leaves the same operator.

The first factor of the conjugated throat is ab⁻¹. Equality with A(1,h′) forces the two throat factors to agree with the target up to a common sign, which yields b = ±a and fixes h′. Under that restriction, comparison of the two horizontal factors gives the projective label and equality of the horizontal signs.

**Theorem 1.3 (Simultaneous conjugacy by an odd frame).**

Lean statement: `D5/S3/Quantum/AURICOmega/Klein64SignedNormalFrames.normal_odd_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64SignedNormalFrames.normal_odd_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a commuting source pair, conjugation by A(a,b) gives the target normal pair exactly when bh⁻¹ = ±a, h′ = aha⁻¹, u′ = ±au⁻¹a⁻¹, and ε′ = ε.

The odd frame applies A(1,h) first and then B(a,bh⁻¹). Conjugation by A(1,h) fixes the throat and replaces u by u⁻¹ in the horizontal gate, using hu = uh. Apply the even frame criterion to that pair.

**Theorem 1.4 (Central sign reversal at a native axial throat).**

Lean statement: `D5/S3/Quantum/AURICOmega/Klein64SignedNormalFrames.native_reversal_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64SignedNormalFrames.native_reversal_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a native throat representative h and a commuting native horizontal representative u, an even frame with native factors takes h to −h and fixes the projective class of u exactly when h is represented by i, j, or k. The frame uses the same native unit as both factors, so the even criterion also preserves the horizontal sign.

A frame that reverses the throat anticommutes with its representative. This forces the throat's real part to vanish, which picks out the three axial labels in the native table. For an axial throat, choose a transverse axis as the conjugating unit. The commuting native horizontal label is either the identity or the throat axis. The transverse conjugation fixes the identity and sends the axis to its negative, preserving its projective class.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64SignedNormalFrames.native_reversal_iff`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64SignedNormalFrames.normal_even_iff`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64SignedNormalFrames.normal_odd_iff`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64SignedNormalFrames.normalize_loop`
- Dependency: [D5/S3/Quantum/AURICOmega/Klein64KleinLoopLifts](Klein64KleinLoopLifts.md)
