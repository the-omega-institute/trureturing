# Glampe equation (10): irreducible nontorsion recognition

## Abstract

Actual irreducible nonunit gibonacci multiplier obstruction.

An actual quadratic extension is supplied by Mathlib QuadraticAlgebra from nonsquare rational discriminant. Trace recurrence inequalities and algebraic integrality recognize all possible finite-order root ratios, and conjugation forces exponential monomial independence in the remaining nonunit branch. The exact rational descent transfers the obstruction to arbitrary coefficient fields. All endpoints direct Lean4.35 standard axioms only.

**Theorem 1.1 (paired_monomials_independent).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeIrreducibleRecognition.paired_monomials_independent`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeIrreducibleRecognition.paired_monomials_independent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Conjugation and a nonunit rational product force equal total degrees; a nontorsion root ratio then forces equal individual exponents.

**Definition 1.2 (TraceRec).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeIrreducibleRecognition.TraceRec`

*Formalization.* `D5/S1/Recurrence/Glampe/GlampeIrreducibleRecognition.TraceRec` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Exact recurrence for traces of two reciprocal powers.

**Theorem 1.3 (traceRec_pair).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeIrreducibleRecognition.traceRec_pair`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeIrreducibleRecognition.traceRec_pair` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Trace recurrence equals the two reciprocal powers.

**Theorem 1.4 (traceRec_rat_cast).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeIrreducibleRecognition.traceRec_rat_cast`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeIrreducibleRecognition.traceRec_rat_cast` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact rational base change of the trace recurrence.

**Theorem 1.5 (traceRec_pos_strict).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeIrreducibleRecognition.traceRec_pos_strict`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeIrreducibleRecognition.traceRec_pos_strict` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Reciprocal trace recurrence is strictly increasing beyond two for a positive trace greater than two.

**Theorem 1.6 (traceRec_pos_gt_two).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeIrreducibleRecognition.traceRec_pos_gt_two`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeIrreducibleRecognition.traceRec_pos_gt_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every positive-index trace exceeds two when the initial trace exceeds two.

**Theorem 1.7 (traceRec_neg).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeIrreducibleRecognition.traceRec_neg`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeIrreducibleRecognition.traceRec_neg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Sign reversal has the exact parity effect on traces.

**Theorem 1.8 (torsion_trace_bound).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeIrreducibleRecognition.torsion_trace_bound`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeIrreducibleRecognition.torsion_trace_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Any root of unity with rational trace has trace between minus two and two; no complex embedding needed.

**Theorem 1.9 (torsion_trace_integer).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeIrreducibleRecognition.torsion_trace_integer`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeIrreducibleRecognition.torsion_trace_integer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A rational torsion trace is an integer by the algebraic integer closure theorem.

**Theorem 1.10 (ratio_torsion_recognition).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeIrreducibleRecognition.ratio_torsion_recognition`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeIrreducibleRecognition.ratio_torsion_recognition` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For nonzero integer recurrence parameters and nonzero discriminant, any finite-order root ratio forces one of the three exact torsion equations.

**Theorem 1.11 (irreducible_nonunit_nontorsion_no_multiplier).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeIrreducibleRecognition.irreducible_nonunit_nontorsion_no_multiplier`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeIrreducibleRecognition.irreducible_nonunit_nontorsion_no_multiplier` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual Eq10 impossible for all k at least two over every characteristic-zero field in the nonsquare discriminant nonunit nontorsion branch, with no assumption of roots or independence.

## References

- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeIrreducibleRecognition.TraceRec`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeIrreducibleRecognition.irreducible_nonunit_nontorsion_no_multiplier`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeIrreducibleRecognition.paired_monomials_independent`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeIrreducibleRecognition.ratio_torsion_recognition`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeIrreducibleRecognition.torsion_trace_bound`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeIrreducibleRecognition.torsion_trace_integer`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeIrreducibleRecognition.traceRec_neg`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeIrreducibleRecognition.traceRec_pair`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeIrreducibleRecognition.traceRec_pos_gt_two`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeIrreducibleRecognition.traceRec_pos_strict`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeIrreducibleRecognition.traceRec_rat_cast`
- Dependency: [D5/S1/Recurrence/Glampe/GlampeCoefficientDescent](GlampeCoefficientDescent.md)
- Dependency: [D5/S1/Recurrence/Glampe/GlampeNonTorsionMultipliers](GlampeNonTorsionMultipliers.md)
