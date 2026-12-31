# Central Stirling conjecture 2 counterexample

## Abstract

The exact modular inclusion-exclusion refutation of the universal central Stirling valuation conjecture, with thirty-three kernel-checked blocks and actual Stirling semantics.

**Definition 1.1 (next Aux).**

Lean statement: `D5/S3/Arith/Stirling/StirlingCentralC2.nextAux`

*Formalization.* `D5/S3/Arith/Stirling/StirlingCentralC2.nextAux` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Updates a literal finite modular Stirling row tail with its preceding column.

**Definition 1.2 (next Row).**

Lean statement: `D5/S3/Arith/Stirling/StirlingCentralC2.nextRow`

*Formalization.* `D5/S3/Arith/Stirling/StirlingCentralC2.nextRow` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The modular transformation of an entire Stirling row.

**Definition 1.3 (stirling Row Mod).**

Lean statement: `D5/S3/Arith/Stirling/StirlingCentralC2.stirlingRowMod`

*Formalization.* `D5/S3/Arith/Stirling/StirlingCentralC2.stirlingRowMod` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The literal finite evaluator initialized at row zero and iterated n times.

**Theorem 1.4 (next Aux length).**

Lean statement: `D5/S3/Arith/Stirling/StirlingCentralC2.nextAux_length`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingCentralC2.nextAux_length` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The tail update preserves the exact finite row width.

**Theorem 1.5 (next Row length).**

Lean statement: `D5/S3/Arith/Stirling/StirlingCentralC2.nextRow_length`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingCentralC2.nextRow_length` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The row update preserves the exact finite row width.

**Theorem 1.6 (stirling Row Mod length).**

Lean statement: `D5/S3/Arith/Stirling/StirlingCentralC2.stirlingRowMod_length`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingCentralC2.stirlingRowMod_length` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every evaluator row has the exact row width k+1.

**Theorem 1.7 (next Aux nth).**

Lean statement: `D5/S3/Arith/Stirling/StirlingCentralC2.nextAux_nth`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingCentralC2.nextAux_nth` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact entrywise recurrence of the modular tail update.

**Theorem 1.8 (stirling Row Mod correct).**

Lean statement: `D5/S3/Arith/Stirling/StirlingCentralC2.stirlingRowMod_correct`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingCentralC2.stirlingRowMod_correct` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every modular row entry equals Mathlib's actual Stirling second-kind number modulo the modulus.

**Theorem 1.9 (central c2 refutation from exact rows).**

Lean statement: `D5/S3/Arith/Stirling/StirlingCentralC2.central_c2_refutation_from_exact_rows`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingCentralC2.central_c2_refutation_from_exact_rows` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The universal central Stirling conjecture is contradicted by the two exact c=43 rows.

**Definition 1.10 (alternating Numerator).**

Lean statement: `D5/S3/Arith/Stirling/StirlingCentralC2.alternatingNumerator`

*Formalization.* `D5/S3/Arith/Stirling/StirlingCentralC2.alternatingNumerator` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The literal signed binomial inclusion-exclusion numerator.

**Theorem 1.11 (actual signed inclusion exclusion).**

Lean statement: `D5/S3/Arith/Stirling/StirlingCentralC2.actual_signed_inclusion_exclusion`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingCentralC2.actual_signed_inclusion_exclusion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Unconditional signed inclusion-exclusion identity with Mathlib's actual Stirling number, proved by induction.

**Definition 1.12 (next Choose).**

Lean statement: `D5/S3/Arith/Stirling/StirlingCentralC2.nextChoose`

*Formalization.* `D5/S3/Arith/Stirling/StirlingCentralC2.nextChoose` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The exact iterative binomial coefficient successor arithmetic.

**Theorem 1.13 (next Choose correct).**

Lean statement: `D5/S3/Arith/Stirling/StirlingCentralC2.nextChoose_correct`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingCentralC2.nextChoose_correct` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The iterative binomial successor agrees with Mathlib's choose.

**Definition 1.14 (modular Term).**

Lean statement: `D5/S3/Arith/Stirling/StirlingCentralC2.modularTerm`

*Formalization.* `D5/S3/Arith/Stirling/StirlingCentralC2.modularTerm` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

One literal signed inclusion-exclusion term using verified modular exponentiation by squaring.

**Definition 1.15 (actual Term).**

Lean statement: `D5/S3/Arith/Stirling/StirlingCentralC2.actualTerm`

*Formalization.* `D5/S3/Arith/Stirling/StirlingCentralC2.actualTerm` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

One ordinary signed inclusion-exclusion term before reduction.

**Definition 1.16 (actual Range).**

Lean statement: `D5/S3/Arith/Stirling/StirlingCentralC2.actualRange`

*Formalization.* `D5/S3/Arith/Stirling/StirlingCentralC2.actualRange` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The actual signed finite term range starting at j.

**Definition 1.17 (eval Block).**

Lean statement: `D5/S3/Arith/Stirling/StirlingCentralC2.evalBlock`

*Formalization.* `D5/S3/Arith/Stirling/StirlingCentralC2.evalBlock` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The exact finite modular block evaluator carrying the binomial state across terms.

**Theorem 1.18 (modular Term correct).**

Lean statement: `D5/S3/Arith/Stirling/StirlingCentralC2.modularTerm_correct`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingCentralC2.modularTerm_correct` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each modular term equals the true signed term modulo the modulus.

**Theorem 1.19 (actual Range succ).**

Lean statement: `D5/S3/Arith/Stirling/StirlingCentralC2.actualRange_succ`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingCentralC2.actualRange_succ` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact first-term recurrence for the true signed finite range.

**Theorem 1.20 (eval Block correct).**

Lean statement: `D5/S3/Arith/Stirling/StirlingCentralC2.evalBlock_correct`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingCentralC2.evalBlock_correct` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every evaluated block yields the actual final binomial coefficient and actual modular term-range sum.

**Theorem 1.21 (actual Range append).**

Lean statement: `D5/S3/Arith/Stirling/StirlingCentralC2.actualRange_append`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingCentralC2.actualRange_append` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Splitting an actual signed term range is exact.

**Theorem 1.22 (actual Range zero).**

Lean statement: `D5/S3/Arith/Stirling/StirlingCentralC2.actualRange_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingCentralC2.actualRange_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The complete actual signed term range equals the signed numerator.

**Theorem 1.23 (certificate Start).**

Lean statement: `D5/S3/Arith/Stirling/StirlingCentralC2.certificateStart`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingCentralC2.certificateStart` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact empty-range and initial binomial certificate.

**Theorem 1.24 (certificate Step).**

Lean statement: `D5/S3/Arith/Stirling/StirlingCentralC2.certificateStep`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingCentralC2.certificateStep` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Composition of an independently computed block with a prior block certificate, without assumptions about the final sum.

**Definition 1.25 (factorial Mod).**

Lean statement: `D5/S3/Arith/Stirling/StirlingCentralC2.factorialMod`

*Formalization.* `D5/S3/Arith/Stirling/StirlingCentralC2.factorialMod` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The finite exact modular factorial evaluator.

**Theorem 1.26 (factorial Mod correct).**

Lean statement: `D5/S3/Arith/Stirling/StirlingCentralC2.factorialMod_correct`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingCentralC2.factorialMod_correct` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The modular factorial evaluator equals the actual Mathlib factorial modulo the modulus.

**Theorem 1.27 (signed residue extract).**

Lean statement: `D5/S3/Arith/Stirling/StirlingCentralC2.signed_residue_extract`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingCentralC2.signed_residue_extract` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Cancels the exact power-of-two part of the factorial and the coprime odd part to recover an actual Stirling residue.

**Theorem 1.28 (c2 h5 signed numerator).**

Lean statement: `D5/S3/Arith/Stirling/StirlingCentralC2.c2_h5_signed_numerator`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingCentralC2.c2_h5_signed_numerator` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first full signed numerator congruence at h=5, certified by eleven closed exact block proofs.

**Theorem 1.29 (c2 h5 stirling residue).**

Lean statement: `D5/S3/Arith/Stirling/StirlingCentralC2.c2_h5_stirling_residue`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingCentralC2.c2_h5_stirling_residue` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Unconditional actual S(1374,687) ≡ 22528 mod 32768, giving valuation 11.

**Theorem 1.30 (c2 h6 signed numerator).**

Lean statement: `D5/S3/Arith/Stirling/StirlingCentralC2.c2_h6_signed_numerator`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingCentralC2.c2_h6_signed_numerator` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The second full signed numerator congruence at h=6, certified by twenty-two closed exact block proofs.

**Theorem 1.31 (c2 h6 stirling residue).**

Lean statement: `D5/S3/Arith/Stirling/StirlingCentralC2.c2_h6_stirling_residue`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingCentralC2.c2_h6_stirling_residue` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Unconditional actual S(2750,1375) ≡ 16384 mod 32768, giving valuation 14.

**Theorem 1.32 (central c2 refuted).**

Lean statement: `D5/S3/Arith/Stirling/StirlingCentralC2.central_c2_refuted`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingCentralC2.central_c2_refuted` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Unconditional kernel-level refutation of the 2025 conjecture: at c=43 no integer j can satisfy the predicted valuation for all h≥5.

## References

- Truth anchor: `D5/S3/Arith/Stirling/StirlingCentralC2.actualRange`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingCentralC2.actualRange_append`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingCentralC2.actualRange_succ`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingCentralC2.actualRange_zero`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingCentralC2.actualTerm`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingCentralC2.actual_signed_inclusion_exclusion`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingCentralC2.alternatingNumerator`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingCentralC2.c2_h5_signed_numerator`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingCentralC2.c2_h5_stirling_residue`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingCentralC2.c2_h6_signed_numerator`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingCentralC2.c2_h6_stirling_residue`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingCentralC2.central_c2_refutation_from_exact_rows`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingCentralC2.central_c2_refuted`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingCentralC2.certificateStart`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingCentralC2.certificateStep`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingCentralC2.evalBlock`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingCentralC2.evalBlock_correct`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingCentralC2.factorialMod`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingCentralC2.factorialMod_correct`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingCentralC2.modularTerm`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingCentralC2.modularTerm_correct`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingCentralC2.nextAux`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingCentralC2.nextAux_length`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingCentralC2.nextAux_nth`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingCentralC2.nextChoose`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingCentralC2.nextChoose_correct`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingCentralC2.nextRow`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingCentralC2.nextRow_length`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingCentralC2.signed_residue_extract`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingCentralC2.stirlingRowMod`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingCentralC2.stirlingRowMod_correct`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingCentralC2.stirlingRowMod_length`
