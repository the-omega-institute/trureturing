# A cyclic marker and a signed edge half turn

## Abstract

A cyclic marker in the same trial as a signed edge half turn.

**Theorem 1.1 (Path-only indistinguishability).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/Holonomy/SharedFrameMarker.identical_path_laws`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/Holonomy/SharedFrameMarker.identical_path_laws` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two opposite signed half turns on any coordinate-edge pair give the same probability to every event of transported path matrices. The frame is chosen by eight equiprobable tickets, two for the identity and one for each of the six oriented coordinate quarter turns.

**Theorem 1.2 (The six path outcomes).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/Holonomy/SharedFrameMarker.path_mass_profile`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/Holonomy/SharedFrameMarker.path_mass_profile` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two original edge orientations each have probability one quarter. The four orientations on the other two edges each have probability one eighth. This accounts for all the mass for either input.

**Theorem 1.3 (The score for arbitrary frame draws).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/Holonomy/SharedFrameMarker.scalar_is_sign`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/Holonomy/SharedFrameMarker.scalar_is_sign` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every transported cyclic marker has zero diagonal and one nonzero entry of magnitude one on each unordered off-diagonal pair. The half turn has two symmetric entries on its edge. Exactly one contributes to the Frobenius score, so the score is plus or minus one for every choice of the two draws.

**Theorem 1.4 (The score in a shared draw).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/Holonomy/SharedFrameMarker.shared_score`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/Holonomy/SharedFrameMarker.shared_score` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When marker and half turn share a sampled frame, orthogonal invariance makes the Frobenius inner product equal to the original edge sign.

**Theorem 1.5 (The scalar score law).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/Holonomy/SharedFrameMarker.positive_score_mass`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/Holonomy/SharedFrameMarker.positive_score_mass` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The scalar is a fair sign when the two frames are drawn independently, allowing accidental equality. Choose the shared branch independently of the input and frame samples with probability alpha. For positive and negative input, the probabilities of a positive sign are respectively (1 + alpha)/2 and (1 - alpha)/2.

**Theorem 1.6 (Exact total variation of full records).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/Holonomy/SharedFrameMarker.full_joint_total_variation`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/Holonomy/SharedFrameMarker.full_joint_total_variation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For alpha between zero and one, the absolute probability difference is at most alpha for every event in the full marker and path record. The positive Frobenius score event attains alpha.

**Theorem 1.7 (The optimal equal-prior decision).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/Holonomy/SharedFrameMarker.equal_prior_optimum`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/Holonomy/SharedFrameMarker.equal_prior_optimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With equal priors, a positive score attains success probability (1 + alpha)/2. No other event decision on one full record has larger success probability.

**Theorem 1.8 (Three signed cyclic markers recover the missing entries).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/Holonomy/SharedFrameMarker.three_markers_recover`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/Holonomy/SharedFrameMarker.three_markers_recover` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Keep the real response fixed across settings. The three settings can use independently drawn frames. Within each setting, apply its common sampled frame to the cyclic marker and the response. Twice the skew part of the ordinary measured mean gives the skew component of the response. Subtract the marker contribution of that component. The corrected scalar rows are (1,1,1), (-1,1,-1), and (-1,-1,1). For corrected values a, b, c, the symmetric off-diagonal entries are -(b+c)/2, (a+b)/2, and (a+c)/2. Any family of fewer than three linear readings of the three entries has a nonzero kernel, since an injective linear map would require a target of dimension at least three.

The source proof is the shared-marker result accompanying formalization request 1619, recorded in request 1616 comment 7437397853.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Holonomy/SharedFrameMarker.equal_prior_optimum`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Holonomy/SharedFrameMarker.full_joint_total_variation`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Holonomy/SharedFrameMarker.identical_path_laws`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Holonomy/SharedFrameMarker.path_mass_profile`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Holonomy/SharedFrameMarker.positive_score_mass`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Holonomy/SharedFrameMarker.scalar_is_sign`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Holonomy/SharedFrameMarker.shared_score`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Holonomy/SharedFrameMarker.three_markers_recover`
- Dependency: [D5/S3/Geometry/UnitQuaternions/Holonomy/OctantTraceFrame](OctantTraceFrame.md)
- Dependency: [D5/S3/Geometry/UnitQuaternions/Holonomy/SingularTangentContinuation/Kernel](SingularTangentContinuation/Kernel.md)
