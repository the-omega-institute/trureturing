# Two exact pair deficiencies within a single bilateral orbit

## Abstract

Exact cyclic and even-sign quaternion images of one native seed.

**Theorem 1.1 (The seed and its two conjugation images have a common squared norm).**

Lean statement: `D5/S3/Quantum/AURICOmega/NativeSeedTwoScale.seed_shells`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/NativeSeedTwoScale.seed_shells` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The integer quaternion numerator (u,v,v,v+w), its cyclic image and the two-sign-flip image all have the same squared norm N=u²+2v²+(v+w)².

**Theorem 1.2 (The cyclic image has exact homogeneous deficit w²).**

Lean statement: `D5/S3/Quantum/AURICOmega/NativeSeedTwoScale.cyclic_deficiency`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/NativeSeedTwoScale.cyclic_deficiency` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Subtracting the seed-to-cyclic mixed dot from the common shell yields w². When the common squared norm is positive, division by that squared norm gives the normalized scalar deficiency.

**Theorem 1.3 (The even-sign image has homogeneous deficit 4v²).**

Lean statement: `D5/S3/Quantum/AURICOmega/NativeSeedTwoScale.even_flip_deficiency`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/NativeSeedTwoScale.even_flip_deficiency` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The same shell minus the seed-to-flipped mixed dot is 4v². When the common squared norm is positive, division by that squared norm gives the second normalized scalar deficiency. Both are positive with the cyclic deficit smaller when 0<|w|<2|v|. In the drifting family |w|/|v|→0 and v²/N→0 give two distinct vanishing scales.

**Theorem 1.4 (Hurwitz rotor conjugation produces both exact images).**

Lean statement: `D5/S3/Quantum/AURICOmega/NativeSeedTwoScale.exact_conjugation_images`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/NativeSeedTwoScale.exact_conjugation_images` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Multiplying on the left by the homogeneous rotor (1,1,1,1) and on the right by its quaternion conjugate gives four times the cyclic image. Its unit normalization is (1,1,1,1)/2. For the unit rotor k the same operation gives the even sign flip exactly.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/NativeSeedTwoScale.cyclic_deficiency`
- Truth anchor: `D5/S3/Quantum/AURICOmega/NativeSeedTwoScale.even_flip_deficiency`
- Truth anchor: `D5/S3/Quantum/AURICOmega/NativeSeedTwoScale.exact_conjugation_images`
- Truth anchor: `D5/S3/Quantum/AURICOmega/NativeSeedTwoScale.seed_shells`
