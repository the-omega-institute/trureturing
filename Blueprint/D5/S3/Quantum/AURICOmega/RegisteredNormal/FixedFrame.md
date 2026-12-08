# Fixed analyzers for registered normal returns

## Abstract

The centered fixed-frame probe dot reads the oriented moment of a registered normal return.

**Theorem 1.1 (The fixed analyzer reads the symmetric and oriented terms).**

Lean statement: `D5/S3/Quantum/AURICOmega/RegisteredNormal/FixedFrame.fixed_frame_displacement_dot`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RegisteredNormal/FixedFrame.fixed_frame_displacement_dot` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Expand the Hamilton commutator multiplied by the conjugate of the right quaternion. Its scalar coordinate vanishes. Its imaginary coordinates give a symmetric mixed moment and a signed volume multiplied by the real coordinate of the right quaternion.

Left multiplication by the starting normal scales the dot by its squared norm.

**Theorem 1.2 (The displacement Gram gives the symmetric part).**

Lean statement: `D5/S3/Quantum/AURICOmega/RegisteredNormal/FixedFrame.displacement_gram_eq_neg_symmetric`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RegisteredNormal/FixedFrame.displacement_gram_eq_neg_symmetric` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The sum of the two directed dots multiplied by the negative squared right norm equals the corresponding displacement Gram entry. This is the expansion of the Gram of the difference between rescaled conjugation and the rescaled identity.

**Theorem 1.3 (Centering leaves the signed volume in cleared units).**

Lean statement: `D5/S3/Quantum/AURICOmega/RegisteredNormal/FixedFrame.centered_displacement_dot`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RegisteredNormal/FixedFrame.centered_displacement_dot` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Multiply the directed dot by twice the squared right norm and add the mixed displacement Gram entry. The two symmetric terms cancel. The remaining signed volume has coefficient four times the squared right norm times the real coordinate of the right quaternion.

**Theorem 1.4 (The cleared closed-word displacement stays in the starting frame).**

Lean statement: `D5/S3/Quantum/AURICOmega/RegisteredNormal/FixedFrame.registered_fixed_frame_displacement`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RegisteredNormal/FixedFrame.registered_fixed_frame_displacement` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Closed-word registration moves the left product through the starting normal. Subtracting the rescaled input gives the same cleared conjugation displacement for every probe in that frame.

**Theorem 1.5 (A fixed analyzer and a Gram entry determine the centered signed reading).**

Lean statement: `D5/S3/Quantum/AURICOmega/RegisteredNormal/FixedFrame.registered_fixed_frame_centered`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RegisteredNormal/FixedFrame.registered_fixed_frame_centered` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use the same starting normal to prepare the probe and analyzer. The two measured dots carry the same squared starting norm, so the centered identity for cleared quaternion displacements applies directly.

The polynomial identity includes zero guard and singular norm.

**Theorem 1.6 (Positive cyclic fixed analyzers give the three signed coordinates).**

Lean statement: `D5/S3/Quantum/AURICOmega/RegisteredNormal/FixedFrame.registered_fixed_frame_centered_cyclic`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RegisteredNormal/FixedFrame.registered_fixed_frame_centered_cyclic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The ordered probe and analyzer pairs (j, k), (k, i), and (i, j) read the x, y, and z coordinates of the right quaternion, respectively, each multiplied by the same coefficient. When this coefficient is nonzero, division recovers the signed coordinates.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/RegisteredNormal/FixedFrame.centered_displacement_dot`
- Truth anchor: `D5/S3/Quantum/AURICOmega/RegisteredNormal/FixedFrame.displacement_gram_eq_neg_symmetric`
- Truth anchor: `D5/S3/Quantum/AURICOmega/RegisteredNormal/FixedFrame.fixed_frame_displacement_dot`
- Truth anchor: `D5/S3/Quantum/AURICOmega/RegisteredNormal/FixedFrame.registered_fixed_frame_centered`
- Truth anchor: `D5/S3/Quantum/AURICOmega/RegisteredNormal/FixedFrame.registered_fixed_frame_centered_cyclic`
- Truth anchor: `D5/S3/Quantum/AURICOmega/RegisteredNormal/FixedFrame.registered_fixed_frame_displacement`
- Dependency: [D5/S3/Quantum/AURICOmega/RegisteredNormalProbeGram](../RegisteredNormalProbeGram.md)
