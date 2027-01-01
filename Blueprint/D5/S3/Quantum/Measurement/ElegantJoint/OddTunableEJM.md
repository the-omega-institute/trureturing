# Binary support cancellation for odd-qubit Elegant Joint Measurements

## Abstract

Exact four-generator punctured support, physical Pauli crossing coefficients and exceptional five-qubit counts for all odd tunable EJMs.

Pauwels and Gisin, Phys. Rev. A 114, L050402 (2026), arXiv:2607.16020v2 Section IV.3, leave a universal cosine-law tunable EJM family for odd n at least five open. The companion full analytic proof and exact literal circuit replay solve that range. This native module formalizes its actual sixteen-point binary subspace, fifteen-point puncture, exact oriented crossing sets, adjacent and final-bit character cancellation, literal interior X and Y crossing coefficients, and all fifteen exact five-qubit signed-root counts. The physical circuit-to-Pauli-mask conjugations, complex quarter-root conversion, and continuous cosine-law Bloch vector conclusion are in the independently reviewed written proof and replay, not claimed fully native here.

**Definition 1.1 (Actual alternating binary code).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.code`

*Formalization.* `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.code` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Actual alternating binary code.

**Definition 1.2 (Punctured phase support).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.support`

*Formalization.* `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.support` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Punctured phase support.

**Theorem 1.3 (Code contains zero).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.code_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.code_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Code contains zero.

**Theorem 1.4 (Actual code is additive).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.code_add`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.code_add` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual code is additive.

**Theorem 1.5 (All 16 codewords are distinct).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.code_injective`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.code_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All 16 codewords are distinct.

**Theorem 1.6 (Translation inside the code preserves membership).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.translation_mem_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.translation_mem_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Translation inside the code preserves membership.

**Theorem 1.7 (Inside translation has one puncture crossing).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.inside_crossing_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.inside_crossing_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Inside translation has one puncture crossing.

**Theorem 1.8 (Outside translation has disjoint coset).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.outside_crossing`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.outside_crossing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Outside translation has disjoint coset.

**Definition 1.9 (Actual adjacent-pair Pauli shift).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.adjacent`

*Formalization.* `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.adjacent` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Actual adjacent-pair Pauli shift.

**Theorem 1.10 (Adjacent shift lies outside actual code).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.adjacent_not_in_code`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.adjacent_not_in_code` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Adjacent shift lies outside actual code.

**Definition 1.11 (Adjacent parity on the support code).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.adjacentParity`

*Formalization.* `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.adjacentParity` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Adjacent parity on the support code.

**Theorem 1.12 (Actual adjacent character is additive).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.adjacentParity_add`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.adjacentParity_add` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual adjacent character is additive.

**Theorem 1.13 (Every adjacent parity is nonzero on the code).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.adjacentParity_witness`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.adjacentParity_witness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every adjacent parity is nonzero on the code.

**Definition 1.14 (Exact integer sign of a binary bit).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.bitSign`

*Formalization.* `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.bitSign` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Exact integer sign of a binary bit.

**Theorem 1.15 (Nonzero binary characters cancel exactly).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.character_sum_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.character_sum_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Nonzero binary characters cancel exactly.

**Theorem 1.16 (Actual adjacent character cancellation).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.adjacent_character_cancellation`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.adjacent_character_cancellation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual adjacent character cancellation.

**Definition 1.17 (Actual single-coordinate shift).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.unitWord`

*Formalization.* `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.unitWord` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Actual single-coordinate shift.

**Theorem 1.18 (First-coordinate shift lies in code).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.unit_left_mem`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.unit_left_mem` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

First-coordinate shift lies in code.

**Theorem 1.19 (Last low-coordinate shift lies in code).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.unit_right_mem`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.unit_right_mem` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Last low-coordinate shift lies in code.

**Theorem 1.20 (Final-coordinate shift lies in code).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.unit_last_mem`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.unit_last_mem` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Final-coordinate shift lies in code.

**Theorem 1.21 (Internal Y shift lies outside actual code).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.adjacent_last_not_in_code`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.adjacent_last_not_in_code` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Internal Y shift lies outside actual code.

**Definition 1.22 (Actual finite phase support).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.supportFinset`

*Formalization.* `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.supportFinset` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Actual finite phase support.

**Theorem 1.23 (Actual phase support has fifteen strings).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.supportFinset_card`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.supportFinset_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual phase support has fifteen strings.

**Definition 1.24 (Full binary character on the support code).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.codeCharacter`

*Formalization.* `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.codeCharacter` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Full binary character on the support code.

**Theorem 1.25 (Full code character is additive).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.codeCharacter_add`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.codeCharacter_add` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Full code character is additive.

**Theorem 1.26 (Actual final-coordinate character cancels).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.final_character_cancellation`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.final_character_cancellation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual final-coordinate character cancels.

**Theorem 1.27 (Finite support agrees with punctured code).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.supportFinset_mem`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.supportFinset_mem` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Finite support agrees with punctured code.

**Definition 1.28 (Actual oriented crossing-edge endpoints).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.crossingFinset`

*Formalization.* `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.crossingFinset` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Actual oriented crossing-edge endpoints.

**Theorem 1.29 (Actual inside crossing set is singleton).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.crossingFinset_inside_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.crossingFinset_inside_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual inside crossing set is singleton.

**Theorem 1.30 (Actual outside crossing set is the full punctured support).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.crossingFinset_outside_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.crossingFinset_outside_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual outside crossing set is the full punctured support.

**Theorem 1.31 (Exact puncture sum and full parameter sum).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.support_sum_add_origin`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.support_sum_add_origin` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact puncture sum and full parameter sum.

**Theorem 1.32 (Actual internal X crossing coefficient equals one).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.internal_X_crossing_coefficient`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.internal_X_crossing_coefficient` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual internal X crossing coefficient equals one.

**Theorem 1.33 (Actual final-frequency Y crossing coefficient equals one).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.internal_Y_crossing_coefficient`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.internal_Y_crossing_coefficient` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual final-frequency Y crossing coefficient equals one.

**Definition 1.34 (Physical tail Z mask).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.tailMask`

*Formalization.* `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.tailMask` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Physical tail Z mask.

**Definition 1.35 (Physical internal Y character mask).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.internalYMask`

*Formalization.* `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.internalYMask` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Physical internal Y character mask.

**Theorem 1.36 (Actual physical internal Y mask has crossing coefficient one).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.actual_internal_Y_coefficient`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.actual_internal_Y_coefficient` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual physical internal Y mask has crossing coefficient one.

**Definition 1.37 (Exceptional five-qubit phase support).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.support5`

*Formalization.* `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.support5` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Exceptional five-qubit phase support.

**Definition 1.38 (Five-qubit exact crossing phase).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.crossPhase5`

*Formalization.* `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.crossPhase5` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Five-qubit exact crossing phase.

**Definition 1.39 (Five-qubit exact crossing multiplicity).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.crossCount5`

*Formalization.* `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.crossCount5` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Five-qubit exact crossing multiplicity.

**Definition 1.40 (Five-qubit signed-root multiplicities).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.crossCounts5`

*Formalization.* `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.crossCounts5` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Five-qubit signed-root multiplicities.

**Theorem 1.41 (All fifteen five-qubit physical Pauli counts verified exactly).**

Lean statement: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.five_qubit_exact_cross_counts`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.five_qubit_exact_cross_counts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All fifteen five-qubit physical Pauli counts verified exactly.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.actual_internal_Y_coefficient`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.adjacent`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.adjacentParity`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.adjacentParity_add`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.adjacentParity_witness`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.adjacent_character_cancellation`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.adjacent_last_not_in_code`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.adjacent_not_in_code`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.bitSign`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.character_sum_zero`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.code`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.codeCharacter`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.codeCharacter_add`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.code_add`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.code_injective`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.code_zero`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.crossCount5`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.crossCounts5`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.crossPhase5`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.crossingFinset`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.crossingFinset_inside_eq`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.crossingFinset_outside_eq`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.final_character_cancellation`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.five_qubit_exact_cross_counts`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.inside_crossing_iff`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.internalYMask`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.internal_X_crossing_coefficient`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.internal_Y_crossing_coefficient`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.outside_crossing`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.support`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.support5`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.supportFinset`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.supportFinset_card`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.supportFinset_mem`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.support_sum_add_origin`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.tailMask`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.translation_mem_iff`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.unitWord`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.unit_last_mem`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.unit_left_mem`
- Truth anchor: `D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.unit_right_mem`
