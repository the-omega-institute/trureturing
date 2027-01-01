# Signed recurrence with a nonfinite binary zero-predicate kernel

## Abstract

LipkaUlasSignObstruction

The exact signed coefficient construction for Lipka–Ulas preprint Question 5.8 (arXiv:2109.15243v1, pp. 29–30). The native module proves actual recurrence seeds and sign-valued coefficients, exact dyadic pulse accumulation and block transfer, and an infinite binary kernel for the zero predicate. The separate analytical proof supplies coefficient automaticity via synchronized finite automata and rules out all other bases by regular power-of-two language pumping; those two bridges and the regular-growth companion are not claimed native.

**Definition 1.1 (Truncated dyadic pulse count).**

Lean statement: `D5/S1/Recurrence/AutomaticSigns/LipkaUlasSignObstruction.powerCount`

*Formalization.* `D5/S1/Recurrence/AutomaticSigns/LipkaUlasSignObstruction.powerCount` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Counts powers of two at or below a positive bound, with a cap.

**Theorem 1.2 (One-step count increment).**

Lean statement: `D5/S1/Recurrence/AutomaticSigns/LipkaUlasSignObstruction.powerCount_succ`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/AutomaticSigns/LipkaUlasSignObstruction.powerCount_succ` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The count changes by at most one.

**Definition 1.3 (Literal dyadic pulse accumulator).**

Lean statement: `D5/S1/Recurrence/AutomaticSigns/LipkaUlasSignObstruction.pulseSum`

*Formalization.* `D5/S1/Recurrence/AutomaticSigns/LipkaUlasSignObstruction.pulseSum` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Both pulse trains are represented by exact bounded logarithmic counting.

**Theorem 1.4 (Four allowed pulse values).**

Lean statement: `D5/S1/Recurrence/AutomaticSigns/LipkaUlasSignObstruction.pulse_range`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/AutomaticSigns/LipkaUlasSignObstruction.pulse_range` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All successive differences are −2, −1, zero, or 2.

**Theorem 1.5 (Universal dyadic sum witness).**

Lean statement: `D5/S1/Recurrence/AutomaticSigns/LipkaUlasSignObstruction.pulseSum_witness`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/AutomaticSigns/LipkaUlasSignObstruction.pulseSum_witness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At each binary witness the accumulator equals the difference of the two exponents.

**Definition 1.6 (Literal sign word).**

Lean statement: `D5/S1/Recurrence/AutomaticSigns/LipkaUlasSignObstruction.block`

*Formalization.* `D5/S1/Recurrence/AutomaticSigns/LipkaUlasSignObstruction.block` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Selects a length-twelve coefficient word from the actual pulse.

**Definition 1.7 (Scalar recurrence coefficient).**

Lean statement: `D5/S1/Recurrence/AutomaticSigns/LipkaUlasSignObstruction.coeff`

*Formalization.* `D5/S1/Recurrence/AutomaticSigns/LipkaUlasSignObstruction.coeff` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The coefficient at an arbitrary recurrence index.

**Theorem 1.8 (All coefficients are signs).**

Lean statement: `D5/S1/Recurrence/AutomaticSigns/LipkaUlasSignObstruction.coeff_is_sign`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/AutomaticSigns/LipkaUlasSignObstruction.coeff_is_sign` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every entry belongs to {-1,+1}.

**Theorem 1.9 (Actual block transfer).**

Lean statement: `D5/S1/Recurrence/AutomaticSigns/LipkaUlasSignObstruction.state_block_transfer`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/AutomaticSigns/LipkaUlasSignObstruction.state_block_transfer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The twelve steps realize the exact lower-shear transfer.

**Theorem 1.10 (All literal block states).**

Lean statement: `D5/S1/Recurrence/AutomaticSigns/LipkaUlasSignObstruction.state_after_blocks`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/AutomaticSigns/LipkaUlasSignObstruction.state_after_blocks` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Inductively recover the true sampled scalar values.

**Definition 1.11 (Literal signed Fibonacci recurrence).**

Lean statement: `D5/S1/Recurrence/AutomaticSigns/LipkaUlasSignObstruction.seq`

*Formalization.* `D5/S1/Recurrence/AutomaticSigns/LipkaUlasSignObstruction.seq` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Read the original sequence from the actual scalar states.

**Theorem 1.12 (Zero seed).**

Lean statement: `D5/S1/Recurrence/AutomaticSigns/LipkaUlasSignObstruction.seq_zero`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/AutomaticSigns/LipkaUlasSignObstruction.seq_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The recurrence has its prescribed zero seed.

**Theorem 1.13 (One seed).**

Lean statement: `D5/S1/Recurrence/AutomaticSigns/LipkaUlasSignObstruction.seq_one`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/AutomaticSigns/LipkaUlasSignObstruction.seq_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The recurrence has its prescribed unit seed.

**Theorem 1.14 (Actual scalar recurrence).**

Lean statement: `D5/S1/Recurrence/AutomaticSigns/LipkaUlasSignObstruction.seq_recurrence`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/AutomaticSigns/LipkaUlasSignObstruction.seq_recurrence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The original second-order recurrence holds at every integer index.

**Theorem 1.15 (All binary decimation witnesses).**

Lean statement: `D5/S1/Recurrence/AutomaticSigns/LipkaUlasSignObstruction.seq_kernel_witness`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/AutomaticSigns/LipkaUlasSignObstruction.seq_kernel_witness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal scalar recurrence takes both equal-exponent zeros and nonzero unequal-exponent values.

**Theorem 1.16 (Infinite binary kernel).**

Lean statement: `D5/S1/Recurrence/AutomaticSigns/LipkaUlasSignObstruction.zeroPred_kernel_not_finite`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/AutomaticSigns/LipkaUlasSignObstruction.zeroPred_kernel_not_finite` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual protected finite-kernel interface excludes base-two automaticity of the zero predicate.

## References

- Truth anchor: `D5/S1/Recurrence/AutomaticSigns/LipkaUlasSignObstruction.block`
- Truth anchor: `D5/S1/Recurrence/AutomaticSigns/LipkaUlasSignObstruction.coeff`
- Truth anchor: `D5/S1/Recurrence/AutomaticSigns/LipkaUlasSignObstruction.coeff_is_sign`
- Truth anchor: `D5/S1/Recurrence/AutomaticSigns/LipkaUlasSignObstruction.powerCount`
- Truth anchor: `D5/S1/Recurrence/AutomaticSigns/LipkaUlasSignObstruction.powerCount_succ`
- Truth anchor: `D5/S1/Recurrence/AutomaticSigns/LipkaUlasSignObstruction.pulseSum`
- Truth anchor: `D5/S1/Recurrence/AutomaticSigns/LipkaUlasSignObstruction.pulseSum_witness`
- Truth anchor: `D5/S1/Recurrence/AutomaticSigns/LipkaUlasSignObstruction.pulse_range`
- Truth anchor: `D5/S1/Recurrence/AutomaticSigns/LipkaUlasSignObstruction.seq`
- Truth anchor: `D5/S1/Recurrence/AutomaticSigns/LipkaUlasSignObstruction.seq_kernel_witness`
- Truth anchor: `D5/S1/Recurrence/AutomaticSigns/LipkaUlasSignObstruction.seq_one`
- Truth anchor: `D5/S1/Recurrence/AutomaticSigns/LipkaUlasSignObstruction.seq_recurrence`
- Truth anchor: `D5/S1/Recurrence/AutomaticSigns/LipkaUlasSignObstruction.seq_zero`
- Truth anchor: `D5/S1/Recurrence/AutomaticSigns/LipkaUlasSignObstruction.state_after_blocks`
- Truth anchor: `D5/S1/Recurrence/AutomaticSigns/LipkaUlasSignObstruction.state_block_transfer`
- Truth anchor: `D5/S1/Recurrence/AutomaticSigns/LipkaUlasSignObstruction.zeroPred_kernel_not_finite`
- Dependency: [D5/S0/Automata/FiniteKernelDFAO](../../../S0/Automata/FiniteKernelDFAO.md)
