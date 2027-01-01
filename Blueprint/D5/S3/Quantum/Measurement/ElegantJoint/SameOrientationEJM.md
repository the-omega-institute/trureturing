# Same-orientation Elegant Joint Measurements and actual PPI inequivalence core

## Abstract

Actual period-four affine sign-flip constructions, physical Pauli crossing coefficients, and reduced-purity separation for same-orientation EJMs.

Pauwels–Branciard–Pozas-Kerstjens–Gisin arXiv:2509.01851v2 Section V.1 left the genuinely non-PPI odd-order relaxed identical-marginal question open. The companion analytic theorem constructs identical nonzero regular local Bloch vectors in all orders n at least four, and distinguishes them from every PPI state by unequal two-party purities. This module verifies the actual eight-point affine period-four direction construction, support exclusion, nontrivial adjacent and internal Y characters, literal crossing cancellations, exact n4–8 masks, the actual n5 reduced-density purity numerator computation, and the all-order normalized complex Pauli perturbation norm bound 36/2^n. The full physical circuit conjugation, baseline pair-frequency comparison and final conversion of all signed crossing coefficients to local Bloch/physical pair purity are still covered by the independent written proof and literal replay, not claimed fully native here.

**Definition 1.1 (Three binary generator coordinates).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.Color`

*Formalization.* `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.Color` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Three binary generator coordinates.

**Definition 1.2 (Literal period-four generator columns).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.columns`

*Formalization.* `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.columns` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Literal period-four generator columns.

**Definition 1.3 (Exact four prefix vectors).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.prefixVector`

*Formalization.* `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.prefixVector` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Exact four prefix vectors.

**Definition 1.4 (Periodic column function).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.color`

*Formalization.* `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.color` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Periodic column function.

**Definition 1.5 (Periodic prefix function).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.prefixColor`

*Formalization.* `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.prefixColor` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Periodic prefix function.

**Theorem 1.6 (Exact prefix recursion).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.prefix_step`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.prefix_step` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact prefix recursion.

**Theorem 1.7 (Actual finite prefix sum).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.actual_prefix_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.actual_prefix_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Induction over the period-four recurrence identifies the literal finite prefix sum.

**Theorem 1.8 (Actual finite periodic tail sum).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.actual_tail_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.actual_tail_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Subtract the two exact finite prefixes using the characteristic-two identity.

**Theorem 1.9 (Adjacent X frequency is nonzero).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.adjacent_X_color`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.adjacent_X_color` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Adjacent X frequency is nonzero.

**Theorem 1.10 (Actual internal Y tail frequency is nonzero).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.internal_Y_color`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.internal_Y_color` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual low coordinate plus periodic tail never vanishes, for every admissible order.

**Definition 1.11 (Actual binary periodic direction code).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.periodCode`

*Formalization.* `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.periodCode` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Actual binary periodic direction code.

**Definition 1.12 (Last Y shift affine offset).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.offset`

*Formalization.* `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.offset` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Last Y shift affine offset.

**Definition 1.13 (Literal affine sign-flip support).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.affineSupport`

*Formalization.* `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.affineSupport` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Literal affine sign-flip support.

**Theorem 1.14 (Eight distinct periodic direction words).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.periodCode_injective`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.periodCode_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Eight distinct periodic direction words.

**Theorem 1.15 (Exactly eight affine support labels).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.affineSupport_card`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.affineSupport_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exactly eight affine support labels.

**Theorem 1.16 (All affine support labels have final bit one).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.affineSupport_last`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.affineSupport_last` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All affine support labels have final bit one.

**Definition 1.17 (Binary coefficient dot product).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.dot`

*Formalization.* `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.dot` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Binary coefficient dot product.

**Theorem 1.18 (Dot product additive on right).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.dot_add_right`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.dot_add_right` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Dot product additive on right.

**Theorem 1.19 (Dot product additive on left).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.dot_add_left`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.dot_add_left` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Dot product additive on left.

**Definition 1.20 (Exact signed binary character).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.bitSign`

*Formalization.* `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.bitSign` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Exact signed binary character.

**Theorem 1.21 (Nonzero affine character cancellation).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.affine_character_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.affine_character_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Nonzero affine character cancellation.

**Definition 1.22 (Actual binary word coordinate).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.atBit`

*Formalization.* `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.atBit` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Actual binary word coordinate.

**Theorem 1.23 (Actual affine internal X character sum).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.actual_X_character_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.actual_X_character_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual affine internal X character sum.

**Definition 1.24 (Literal internal Y character).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.yParity`

*Formalization.* `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.yParity` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Literal internal Y character.

**Theorem 1.25 (Actual affine internal Y character sum).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.actual_Y_character_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.actual_Y_character_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual affine internal Y character sum.

**Definition 1.26 (Actual low Hamming weight).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.lowWeight`

*Formalization.* `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.lowWeight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Actual low Hamming weight.

**Theorem 1.27 (Nonzero periodic word has at least four low ones).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.nonzero_periodCode_weight`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.nonzero_periodCode_weight` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two positive evaluations in the four-column code, repeated across two full blocks, give four distinct low ones.

**Theorem 1.28 (Nonzero affine direction retains at least three low ones).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.nonzero_affine_weight`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.nonzero_affine_weight` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The last-Y offset changes only one low coordinate, leaving at least three low ones.

**Theorem 1.29 (Periodic code zero identity).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.periodCode_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.periodCode_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Periodic code zero identity.

**Theorem 1.30 (Periodic code additivity).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.periodCode_add`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.periodCode_add` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Periodic code additivity.

**Theorem 1.31 (All non-offset affine words have low weight at least three).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.affineSupport_other_weight`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.affineSupport_other_weight` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All non-offset affine words have low weight at least three.

**Definition 1.32 (Actual oriented affine crossing collection).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.crossing`

*Formalization.* `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.crossing` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Actual oriented affine crossing collection.

**Theorem 1.33 (Inside translation has no crossing).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.crossing_inside`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.crossing_inside` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Inside translation has no crossing.

**Theorem 1.34 (Outside translation crosses the full affine support).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.crossing_outside`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.crossing_outside` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Outside translation crosses the full affine support.

**Theorem 1.35 (Actual internal X crossing sum vanishes).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.actual_X_crossing_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.actual_X_crossing_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Inside shifts have no crossings; otherwise the actual adjacent character cancels over the complete affine support.

**Theorem 1.36 (Actual interior Y crossing sum vanishes).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.actual_Y_crossing_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.actual_Y_crossing_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual Y shift has final bit one, and its nontrivial affine character cancels over all crossings.

**Definition 1.37 (Literal small-order supports).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.smallSupport`

*Formalization.* `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.smallSupport` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Literal small-order supports.

**Definition 1.38 (Actual finite binary Hamming weight).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.bitWeight`

*Formalization.* `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.bitWeight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Actual finite binary Hamming weight.

**Definition 1.39 (Original EJM phase exponent).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.basePhase`

*Formalization.* `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.basePhase` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Original EJM phase exponent.

**Definition 1.40 (Physical normal-form Pauli mask).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.physicalMask`

*Formalization.* `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.physicalMask` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Physical normal-form Pauli mask.

**Definition 1.41 (Exact real crossing coefficient).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.crossReal`

*Formalization.* `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.crossReal` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Exact real crossing coefficient.

**Definition 1.42 (All physical axes small-order test).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.smallCheck`

*Formalization.* `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.smallCheck` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

All physical axes small-order test.

**Theorem 1.43 (All n4 to n8 physical mask crossing checks).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.all_small_crossings`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.all_small_crossings` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Kernel reduction checks each physical Pauli mask from the literal small-order support, reversing only the last Y component.

**Definition 1.44 (Gaussian integer amplitude pairs).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.Gaussian`

*Formalization.* `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.Gaussian` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Gaussian integer amplitude pairs.

**Definition 1.45 (Gaussian integer addition).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.gAdd`

*Formalization.* `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.gAdd` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Gaussian integer addition.

**Definition 1.46 (Gaussian integer negation).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.gNeg`

*Formalization.* `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.gNeg` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Gaussian integer negation.

**Definition 1.47 (Gaussian integer multiplication).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.gMul`

*Formalization.* `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.gMul` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Gaussian integer multiplication.

**Definition 1.48 (Exact Gaussian conjugation).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.gConj`

*Formalization.* `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.gConj` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Exact Gaussian conjugation.

**Definition 1.49 (Exact Gaussian squared modulus).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.gNormSq`

*Formalization.* `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.gNormSq` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Exact Gaussian squared modulus.

**Definition 1.50 (Exact fourth-root phase).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.iPow`

*Formalization.* `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.iPow` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Exact fourth-root phase.

**Definition 1.51 (Actual five-qubit repaired and sign-flipped phase).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.phase5`

*Formalization.* `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.phase5` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Actual five-qubit repaired and sign-flipped phase.

**Definition 1.52 (Actual five-qubit ket amplitude numerator).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.ket5`

*Formalization.* `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.ket5` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Actual five-qubit ket amplitude numerator.

**Definition 1.53 (Actual pair subsystem coordinate embedding).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.embed5`

*Formalization.* `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.embed5` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Actual pair subsystem coordinate embedding.

**Definition 1.54 (Actual reduced-density entry numerator).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.reduced5`

*Formalization.* `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.reduced5` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Actual reduced-density entry numerator.

**Definition 1.55 (Actual reduced density purity numerator).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.pairPurityNumerator5`

*Formalization.* `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.pairPurityNumerator5` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Actual reduced density purity numerator.

**Theorem 1.56 (Actual unequal pair purities 207/512 and 135/512).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.five_qubit_pair_purities`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.five_qubit_pair_purities` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact Gaussian integer reduced-state entries yield unequal squared Hilbert–Schmidt numerators over the common denominator 4096.

**Theorem 1.57 (Strict scalar gap used by the pair purity comparison).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.pair_purity_strict_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.pair_purity_strict_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Strict scalar gap used by the pair purity comparison.

**Definition 1.58 (Actual binary phase word Hamming weight).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.wordWeight`

*Formalization.* `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.wordWeight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Actual binary phase word Hamming weight.

**Definition 1.59 (Original product unit phase).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.prePhase`

*Formalization.* `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.prePhase` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Original product unit phase.

**Definition 1.60 (Actual repaired and sign-flipped unit phase).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.postPhase`

*Formalization.* `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.postPhase` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Actual repaired and sign-flipped unit phase.

**Theorem 1.61 (Product phase has unit modulus).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.prePhase_norm`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.prePhase_norm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Product phase has unit modulus.

**Theorem 1.62 (Repaired phase has unit modulus).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.postPhase_norm`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.postPhase_norm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Repaired phase has unit modulus.

**Definition 1.63 (Literal monomial Pauli phase factor).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.pauliPhase`

*Formalization.* `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.pauliPhase` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Literal monomial Pauli phase factor.

**Theorem 1.64 (Pauli phase factor has unit modulus).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.pauliPhase_norm`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.pauliPhase_norm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Pauli phase factor has unit modulus.

**Definition 1.65 (Actual normalized phase-frame Pauli expectation).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.pauliExpectation`

*Formalization.* `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.pauliExpectation` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Actual normalized phase-frame Pauli expectation.

**Theorem 1.66 (Actual phase perturbation changes expectation by at most 36/2^n).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.actual_pauli_perturbation_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.actual_pauli_perturbation_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Only edges incident to the nine changed phase labels can contribute; at most eighteen terms, each norm at most two, yield the normalized bound.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.Color`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.Gaussian`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.actual_X_character_sum`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.actual_X_crossing_sum`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.actual_Y_character_sum`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.actual_Y_crossing_sum`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.actual_pauli_perturbation_bound`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.actual_prefix_sum`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.actual_tail_sum`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.adjacent_X_color`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.affineSupport`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.affineSupport_card`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.affineSupport_last`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.affineSupport_other_weight`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.affine_character_zero`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.all_small_crossings`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.atBit`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.basePhase`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.bitSign`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.bitWeight`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.color`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.columns`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.crossReal`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.crossing`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.crossing_inside`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.crossing_outside`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.dot`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.dot_add_left`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.dot_add_right`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.embed5`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.five_qubit_pair_purities`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.gAdd`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.gConj`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.gMul`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.gNeg`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.gNormSq`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.iPow`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.internal_Y_color`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.ket5`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.lowWeight`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.nonzero_affine_weight`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.nonzero_periodCode_weight`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.offset`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.pairPurityNumerator5`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.pair_purity_strict_gap`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.pauliExpectation`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.pauliPhase`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.pauliPhase_norm`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.periodCode`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.periodCode_add`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.periodCode_injective`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.periodCode_zero`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.phase5`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.physicalMask`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.postPhase`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.postPhase_norm`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.prePhase`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.prePhase_norm`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.prefixColor`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.prefixVector`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.prefix_step`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.reduced5`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.smallCheck`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.smallSupport`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.wordWeight`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM.yParity`
