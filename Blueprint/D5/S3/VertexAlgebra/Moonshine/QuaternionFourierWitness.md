# A correlated Fourier space in the Moonshine cube

## Abstract

A correlated Fourier space in the Moonshine cube

Work over a characteristic-two field with a root ω of ω² + ω + 1. In the deleted module of five-coordinate words, let a, b, c, and d be the four vectors with supports {1,2}, {1,3}, {3,4}, and {3,5}. The correlated space is the image of the three-coordinate Fourier synthesis with mode spaces ⟨b⟩, ⟨a,c⟩, and ⟨a,d⟩.

**Theorem 1.1 (The deleted cube).**

Lean statement: `D5/S3/VertexAlgebra/Moonshine/QuaternionFourierWitness.space_deleted`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Moonshine/QuaternionFourierWitness.space_deleted` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All three coordinates of a vector in the image have entry sum zero, since each of the four generating words does.

**Theorem 1.2 (Five independent parameters).**

Lean statement: `D5/S3/VertexAlgebra/Moonshine/QuaternionFourierWitness.space_finrank`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Moonshine/QuaternionFourierWitness.space_finrank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The parameters are recovered from the input by the inverse three-mode Fourier combinations, followed by selecting entries of the resulting words. This proves injectivity and dimension five.

**Theorem 1.3 (Full coordinate projections).**

Lean statement: `D5/S3/VertexAlgebra/Moonshine/QuaternionFourierWitness.space_projects`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Moonshine/QuaternionFourierWitness.space_projects` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every deleted word occurs in each of the three coordinates. An explicit inverse for the first coordinate uses its four independent entries. Rotating the cube transfers it to the other two coordinates.

**Theorem 1.4 (Cyclic rotation).**

Lean statement: `D5/S3/VertexAlgebra/Moonshine/QuaternionFourierWitness.rotate_mem`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Moonshine/QuaternionFourierWitness.rotate_mem` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Cyclic rotation multiplies the two nonconstant Fourier modes by their eigenvalues, preserving their respective mode spaces.

**Theorem 1.5 (Even pairs of transpositions).**

Lean statement: `D5/S3/VertexAlgebra/Moonshine/QuaternionFourierWitness.evenTranspositions_mem`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Moonshine/QuaternionFourierWitness.evenTranspositions_mem` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Transposing the first two entries changes a word by a scalar multiple of a. That scalar is common across the three projections. Applying the transposition in an even number of coordinates cancels the constant Fourier component of the change. The two remaining mode spaces contain a.

**Theorem 1.6 (Hermitian isotropy).**

Lean statement: `D5/S3/VertexAlgebra/Moonshine/QuaternionFourierWitness.space_totally_isotropic`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Moonshine/QuaternionFourierWitness.space_totally_isotropic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When the field involution sends ω to ω², the sum of the three Hermitian dot products vanishes on every pair of vectors in the space. The mixed mode pairings vanish under the three Fourier phases. Each individual mode is totally isotropic, by the supports of its generating words.

**Theorem 1.7 (Two vectors for the group application).**

Lean statement: `D5/S3/VertexAlgebra/Moonshine/QuaternionFourierWitness.witness_mem`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Moonshine/QuaternionFourierWitness.witness_mem` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The explicit vector u and its scalar multiple ωu are in the space. For u use the mode coefficients 1, ω, ω, ω², and ω².

**Theorem 1.8 (Supports of nonzero binary combinations).**

Lean statement: `D5/S3/VertexAlgebra/Moonshine/QuaternionFourierWitness.witness_incidences`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Moonshine/QuaternionFourierWitness.witness_incidences` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each of 1, ω, and 1+ω, the corresponding multiple of u has three nonzero entries in its first two coordinates and four equal nonzero entries in its third. These are the support incidences used by the Monster class lifts in the quaternion calculation.

The group lift and the restriction in degree-four cohomology are separate formalization targets in trureturing-requests #1392.

## References

- Truth anchor: `D5/S3/VertexAlgebra/Moonshine/QuaternionFourierWitness.evenTranspositions_mem`
- Truth anchor: `D5/S3/VertexAlgebra/Moonshine/QuaternionFourierWitness.rotate_mem`
- Truth anchor: `D5/S3/VertexAlgebra/Moonshine/QuaternionFourierWitness.space_deleted`
- Truth anchor: `D5/S3/VertexAlgebra/Moonshine/QuaternionFourierWitness.space_finrank`
- Truth anchor: `D5/S3/VertexAlgebra/Moonshine/QuaternionFourierWitness.space_projects`
- Truth anchor: `D5/S3/VertexAlgebra/Moonshine/QuaternionFourierWitness.space_totally_isotropic`
- Truth anchor: `D5/S3/VertexAlgebra/Moonshine/QuaternionFourierWitness.witness_incidences`
- Truth anchor: `D5/S3/VertexAlgebra/Moonshine/QuaternionFourierWitness.witness_mem`
