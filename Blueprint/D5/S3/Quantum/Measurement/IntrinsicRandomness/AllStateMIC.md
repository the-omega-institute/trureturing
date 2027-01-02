# All-state intrinsic randomness: actual weighted Fourier measurement core

## Abstract

State-adapted rank-one Fourier POVMs, exact uniform Born probabilities and cyclic block extraction.

The accompanying exact proof answers Gutierrez Anco–Nemoz–Brown arXiv:2410.16447v2 Section 4.1 Question 1 by constructing a state-adapted extremal minimally informationally complete POVM in every finite dimension. This native module proves the actual complex-root Fourier measurement construction is rank-one, PSD and normalized, achieves uniform state-weighted probabilities, has a nonzero diagonal-block determinant, and splits into literal Fourier frequency blocks. The all-dimensional off-diagonal Vandermonde separation and determinant perturbation proof, extremality, and conditional entropy consequences remain in the independently reviewed written proof and exact replay, not yet fully formalized here.

**Definition 1.1 (State-adapted spectral weight).**

Lean statement: `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.weight`

*Formalization.* `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.weight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The diagonal probability adaptation, defined for every finite spectral probability vector.

**Definition 1.2 (Actual diagonal Fourier block).**

Lean statement: `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.weightMatrix`

*Formalization.* `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.weightMatrix` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The matrix of the state-adapted weights.

**Theorem 1.3 (Column normalization).**

Lean statement: `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.column_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.column_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Sum the state-adapted weights using the normalization of the probability vector.

**Theorem 1.4 (Uniform state-weighted row sums).**

Lean statement: `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.weighted_row_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.weighted_row_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The adaptation cancels exactly against the actual probability vector.

**Theorem 1.5 (Strict positivity of every weight).**

Lean statement: `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.weight_positive`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.weight_positive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All probability entries lie in the unit interval; small positive epsilon ensures positivity.

**Theorem 1.6 (Exact action of the weight matrix).**

Lean statement: `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.mulVec_formula`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.mulVec_formula` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Computes the action including the scalar sum and rank-one perturbation.

**Theorem 1.7 (Zero kernel of the actual weight block).**

Lean statement: `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.weight_kernel_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.weight_kernel_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Column normalization first forces zero coordinate sum, then the matrix acts by nonzero epsilon.

**Theorem 1.8 (Actual cyclic Fourier orthogonality).**

Lean statement: `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.cyclic_orthogonality`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.cyclic_orthogonality` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Derives exact orthogonality from the primitive complex root, geometric sum and root-power injectivity.

**Definition 1.9 (Chirped weighted amplitude).**

Lean statement: `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.baseVector`

*Formalization.* `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.baseVector` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The exact complex primitive-root chirp times the square root of the positive weight divided by dimension.

**Definition 1.10 (Actual rank-one Fourier effects).**

Lean statement: `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.effects`

*Formalization.* `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.effects` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The literal complex outer products indexed by the two finite outcome coordinates.

**Theorem 1.11 (Actual outer-product entry factorization).**

Lean statement: `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.effects_entry`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.effects_entry` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Separates the exact base amplitude and the two Fourier characters.

**Theorem 1.12 (Positive semidefinite effects).**

Lean statement: `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.effects_posSemidef`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.effects_posSemidef` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal outer products are PSD by the pinned matrix theorem.

**Theorem 1.13 (Actual effect diagonal).**

Lean statement: `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.effects_diagonal`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.effects_diagonal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The phase factors have unit modulus, and the amplitude square is the proper state-adapted weight.

**Theorem 1.14 (Every weighted Born probability is dimension inverse-square).**

Lean statement: `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.uniform_probability`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.uniform_probability` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual diagonal density times the literal effect has exact trace equal to inverse dimension square.

**Theorem 1.15 (Actual complete effects sum to identity).**

Lean statement: `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.effects_normalized`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.effects_normalized` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fourier orthogonality cancels every off-diagonal and the column sums fix every diagonal.

**Theorem 1.16 (Nonzero actual diagonal-block determinant).**

Lean statement: `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.weight_det_ne_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.weight_det_ne_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Kernel elimination gives matrix invertibility and nonzero determinant.

**Theorem 1.17 (Exact rank one of every effect).**

Lean statement: `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.effects_rank_one`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.effects_rank_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Outer-product rank bound and a strictly positive diagonal prove rank exactly one.

**Theorem 1.18 (Uniform rank-one state-adapted finite POVM).**

Lean statement: `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.uniform_rank_one_povm`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.uniform_rank_one_povm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any finite spectral probability vector, including zero entries, the actual complex effects are rank-one PSD, complete, uniform in state-weighted trace and have a nonzero diagonal block determinant.

**Definition 1.19 (Cyclic phase ratio).**

Lean statement: `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.phaseRatio`

*Formalization.* `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.phaseRatio` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The ratio of the actual primitive-root Fourier phases, written using complex conjugation.

**Definition 1.20 (Fourier-extracted effect block).**

Lean statement: `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.fourierBlock`

*Formalization.* `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.fourierBlock` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The actual complex weighted sum of the effects at a fixed Fourier frequency.

**Theorem 1.21 (Literal Fourier block entry and separation).**

Lean statement: `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.fourierBlock_entry`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.fourierBlock_entry` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual Fourier weighted sum retains precisely entries with matching phase ratio; all other entries vanish exactly.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.baseVector`
- Truth anchor: `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.column_sum`
- Truth anchor: `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.cyclic_orthogonality`
- Truth anchor: `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.effects`
- Truth anchor: `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.effects_diagonal`
- Truth anchor: `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.effects_entry`
- Truth anchor: `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.effects_normalized`
- Truth anchor: `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.effects_posSemidef`
- Truth anchor: `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.effects_rank_one`
- Truth anchor: `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.fourierBlock`
- Truth anchor: `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.fourierBlock_entry`
- Truth anchor: `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.mulVec_formula`
- Truth anchor: `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.phaseRatio`
- Truth anchor: `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.uniform_probability`
- Truth anchor: `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.uniform_rank_one_povm`
- Truth anchor: `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.weight`
- Truth anchor: `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.weightMatrix`
- Truth anchor: `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.weight_det_ne_zero`
- Truth anchor: `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.weight_kernel_zero`
- Truth anchor: `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.weight_positive`
- Truth anchor: `D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.weighted_row_sum`
