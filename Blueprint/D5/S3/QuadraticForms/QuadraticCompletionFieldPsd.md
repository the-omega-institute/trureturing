# Exact PSD existence for every real quadratic completion parameter

## Abstract

QuadraticCompletionFieldPsd

This companion consumes the actual parameterized rational pencil and its masked-exposure uniqueness theorem. It constructs an explicit rational complement, proves a full six-column nondegenerate exchange-form congruence and its exact inertia signs, establishes real PSD existence and rank four, and uses rational density to realize every positive rational nonsquare root as a rational rescaling of the missing Gram parameter. The statement concerns rational matrix entries and unrestricted PSD completions, not rational Euclidean coordinates.

**Theorem 1.1 (Exact rational complement J-Gram).**

Lean statement: `D5/S3/QuadraticForms/QuadraticCompletionFieldPsd.complement_gram`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/QuadraticCompletionFieldPsd.complement_gram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The displayed rational two-column complement has the literal exchange-form block.

**Theorem 1.2 (Kernel and complement are exchange-orthogonal).**

Lean statement: `D5/S3/QuadraticForms/QuadraticCompletionFieldPsd.complement_cross_zero`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/QuadraticCompletionFieldPsd.complement_cross_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The polynomial complement is orthogonal to both parameter and conjugate kernel families.

**Theorem 1.3 (Exact determinant of complementary block).**

Lean statement: `D5/S3/QuadraticForms/QuadraticCompletionFieldPsd.complementForm_det`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/QuadraticCompletionFieldPsd.complementForm_det` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The determinant factors through the explicit rational denominator.

**Theorem 1.4 (The conjugate block is positive definite).**

Lean statement: `D5/S3/QuadraticForms/QuadraticCompletionFieldPsd.conjugate_form_posDef`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/QuadraticCompletionFieldPsd.conjugate_form_posDef` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every parameter strictly between two and five halves, its leading principal entry and determinant are positive, and the actual two-dimensional positive-definite predicate follows.

**Theorem 1.5 (The complementary block is negative definite).**

Lean statement: `D5/S3/QuadraticForms/QuadraticCompletionFieldPsd.neg_complement_posDef`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/QuadraticCompletionFieldPsd.neg_complement_posDef` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The negated actual two-by-two matrix is positive definite throughout the full parameter interval.

**Theorem 1.6 (Full polynomial numerator acts on the rational complement).**

Lean statement: `D5/S3/QuadraticForms/QuadraticCompletionFieldPsd.numer_complement`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/QuadraticCompletionFieldPsd.numer_complement` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual denominator-controlled six-by-six pencil has the expected negative-three eigen-action in exchange coordinates.

**Theorem 1.7 (The pencil acts on its rational complement).**

Lean statement: `D5/S3/QuadraticForms/QuadraticCompletionFieldPsd.pencil_complement`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/QuadraticCompletionFieldPsd.pencil_complement` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact pencil coefficient is t minus three after conversion from the exchange form.

**Theorem 1.8 (The pencil acts on the conjugate kernel columns).**

Lean statement: `D5/S3/QuadraticForms/QuadraticCompletionFieldPsd.pencil_conjugate`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/QuadraticCompletionFieldPsd.pencil_conjugate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact scalar factor is twice the parameter on the other quadratic embedding.

**Theorem 1.9 (Full exchange congruence splits into three blocks).**

Lean statement: `D5/S3/QuadraticForms/QuadraticCompletionFieldPsd.basis_exchange`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/QuadraticCompletionFieldPsd.basis_exchange` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The six actual columns assemble the two conjugate kernel families and the rational complement, and all cross blocks vanish.

**Theorem 1.10 (The full congruence determinant is nonzero).**

Lean statement: `D5/S3/QuadraticForms/QuadraticCompletionFieldPsd.basis_exchange_det_ne_zero`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/QuadraticCompletionFieldPsd.basis_exchange_det_ne_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual determinant is a product of the three nonzero local determinants, proving the candidate basis has no hidden singularity.

**Theorem 1.11 (The actual six-column matrix is surjective).**

Lean statement: `D5/S3/QuadraticForms/QuadraticCompletionFieldPsd.basis_surjective`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/QuadraticCompletionFieldPsd.basis_surjective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Invertibility of the exchange congruence gives injectivity, and equal finite dimensions yield a right inverse.

**Theorem 1.12 (Exact rank-four PSD congruence).**

Lean statement: `D5/S3/QuadraticForms/QuadraticCompletionFieldPsd.basis_pencil`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/QuadraticCompletionFieldPsd.basis_pencil` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The rational pencil congruence has zero first block and the two positive weighted remaining blocks, with zero cross blocks.

**Theorem 1.13 (Existence of the actual PSD completion).**

Lean statement: `D5/S3/QuadraticForms/QuadraticCompletionFieldPsd.pencil_psd`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/QuadraticCompletionFieldPsd.pencil_psd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact congruence and actual right inverse transfer positive semidefiniteness back to the literal rational-coefficient pencil.

**Theorem 1.14 (The congruence preserves the exact matrix rank).**

Lean statement: `D5/S3/QuadraticForms/QuadraticCompletionFieldPsd.basis_congruence_rank`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/QuadraticCompletionFieldPsd.basis_congruence_rank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both rank inequalities follow from multiplication and the genuine inverse furnished by the basis.

**Theorem 1.15 (The real PSD completion has exactly rank four).**

Lean statement: `D5/S3/QuadraticForms/QuadraticCompletionFieldPsd.pencil_rank_four`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/QuadraticCompletionFieldPsd.pencil_rank_four` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The zero first block and two invertible lower blocks force exact rank four, transferred by congruence.

**Theorem 1.16 (Existence, uniqueness and irrational rational-mask obstruction).**

Lean statement: `D5/S3/QuadraticForms/QuadraticCompletionFieldPsd.explicit_quadratic_completion`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/QuadraticCompletionFieldPsd.explicit_quadratic_completion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every irrational t in the valid open interval with rational square d, the explicit pencil is PSD rank four, is the only real PSD completion of its actual literal mask, and no rational completion exists.

**Theorem 1.17 (Every positive rational nonsquare admits a sharp six-vertex obstruction).**

Lean statement: `D5/S3/QuadraticForms/QuadraticCompletionFieldPsd.all_real_quadratic_parameters`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/QuadraticCompletionFieldPsd.all_real_quadratic_parameters` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Rational density rescales the positive square root into the interval of the exact family; the parameter is a nonzero rational multiple of the original square root. All three missing entries are rational translates of that parameter by the imported native core. This proves the six-vertex rational-field obstruction, not a native classification of multiquadratic composita or arbitrary graph transfer.

## References

- Truth anchor: `D5/S3/QuadraticForms/QuadraticCompletionFieldPsd.all_real_quadratic_parameters`
- Truth anchor: `D5/S3/QuadraticForms/QuadraticCompletionFieldPsd.basis_congruence_rank`
- Truth anchor: `D5/S3/QuadraticForms/QuadraticCompletionFieldPsd.basis_exchange`
- Truth anchor: `D5/S3/QuadraticForms/QuadraticCompletionFieldPsd.basis_exchange_det_ne_zero`
- Truth anchor: `D5/S3/QuadraticForms/QuadraticCompletionFieldPsd.basis_pencil`
- Truth anchor: `D5/S3/QuadraticForms/QuadraticCompletionFieldPsd.basis_surjective`
- Truth anchor: `D5/S3/QuadraticForms/QuadraticCompletionFieldPsd.complementForm_det`
- Truth anchor: `D5/S3/QuadraticForms/QuadraticCompletionFieldPsd.complement_cross_zero`
- Truth anchor: `D5/S3/QuadraticForms/QuadraticCompletionFieldPsd.complement_gram`
- Truth anchor: `D5/S3/QuadraticForms/QuadraticCompletionFieldPsd.conjugate_form_posDef`
- Truth anchor: `D5/S3/QuadraticForms/QuadraticCompletionFieldPsd.explicit_quadratic_completion`
- Truth anchor: `D5/S3/QuadraticForms/QuadraticCompletionFieldPsd.neg_complement_posDef`
- Truth anchor: `D5/S3/QuadraticForms/QuadraticCompletionFieldPsd.numer_complement`
- Truth anchor: `D5/S3/QuadraticForms/QuadraticCompletionFieldPsd.pencil_complement`
- Truth anchor: `D5/S3/QuadraticForms/QuadraticCompletionFieldPsd.pencil_conjugate`
- Truth anchor: `D5/S3/QuadraticForms/QuadraticCompletionFieldPsd.pencil_psd`
- Truth anchor: `D5/S3/QuadraticForms/QuadraticCompletionFieldPsd.pencil_rank_four`
- Dependency: [D5/S3/QuadraticForms/QuadraticCompletionFields](QuadraticCompletionFields.md)
