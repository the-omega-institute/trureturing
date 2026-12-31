# Explicit quadratic Gram pencil and masked exposure

## Abstract

QuadraticCompletionFields

The six-vertex complete multipartite rational PSD obstruction extends to every real quadratic field by a polynomial kernel family and rational matrix pencil. This native component proves the actual parameterized Gram identities, weighted PSD exposure, uniqueness implication for arbitrary-rank completions, and explicitly denominator-controlled rational masks excluding rational completions. The existence and inertia of the proposed real PSD pencil for all parameters are established in the companion written proof; this module does not claim native validation of that existence argument.

**Theorem 1.1 (Exact parameterized J-Gram block).**

Lean statement: `D5/S3/QuadraticForms/QuadraticCompletionFields.exchange_gram`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/QuadraticCompletionFields.exchange_gram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual six-by-two polynomial kernel table has the displayed two-by-two exchange-form Gram block for every real parameter.

**Theorem 1.2 (Conjugate exchange-form subspaces are orthogonal).**

Lean statement: `D5/S3/QuadraticForms/QuadraticCompletionFields.conjugate_cross_zero`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/QuadraticCompletionFields.conjugate_cross_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact bilinear pairing of the t and minus-t kernel columns vanishes identically.

**Theorem 1.3 (Exact determinant of local Gram block).**

Lean statement: `D5/S3/QuadraticForms/QuadraticCompletionFields.pairedForm_det`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/QuadraticCompletionFields.pairedForm_det` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Its determinant is the exact polynomial in t used in the arithmetic classification.

**Theorem 1.4 (Actual stress vanishes on all three missing entries).**

Lean statement: `D5/S3/QuadraticForms/QuadraticCompletionFields.stress_mask_zero`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/QuadraticCompletionFields.stress_mask_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The positive weighted two-column stress expression vanishes on every paired omitted edge.

**Theorem 1.5 (Every literal kernel row is nonzero).**

Lean statement: `D5/S3/QuadraticForms/QuadraticCompletionFields.kernel_row_nonzero`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/QuadraticCompletionFields.kernel_row_nonzero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For t greater than two, the polynomial entries provide a nonzero column choice in every row.

**Theorem 1.6 (All agreeing matrices have the same exposed mass).**

Lean statement: `D5/S3/QuadraticForms/QuadraticCompletionFields.exposure_agrees`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/QuadraticCompletionFields.exposure_agrees` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The weighted quadratic expression equals a matrix-entry sum whose coefficients vanish at every unspecified partner.

**Theorem 1.7 (PSD zero-exposure gives actual kernel columns).**

Lean statement: `D5/S3/QuadraticForms/QuadraticCompletionFields.kernel_of_exposure_zero`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/QuadraticCompletionFields.kernel_of_exposure_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both weighted nonnegative quadratic forms vanish separately; the Mathlib PSD kernel theorem gives the full matrix annihilation.

**Theorem 1.8 (Literal mask has at most one PSD completion under kernel relation).**

Lean statement: `D5/S3/QuadraticForms/QuadraticCompletionFields.unique_psd_completion`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/QuadraticCompletionFields.unique_psd_completion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every agreeing PSD matrix shares the prescribed kernel and hence every free pair entry. The theorem has no rank restriction and explicitly assumes annihilation of the candidate.

**Theorem 1.9 (Missing entries carry the exact affine parameter).**

Lean statement: `D5/S3/QuadraticForms/QuadraticCompletionFields.missing_entry_pencil`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/QuadraticCompletionFields.missing_entry_pencil` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The three omitted off-diagonals all equal their rational base entry plus t.

**Theorem 1.10 (All specified entries are rational base entries).**

Lean statement: `D5/S3/QuadraticForms/QuadraticCompletionFields.specified_entry_pencil`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/QuadraticCompletionFields.specified_entry_pencil` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every position other than the paired missing entries retains the exact rational entry.

**Theorem 1.11 (An irrational exposed affine pencil excludes rational PSD completion).**

Lean statement: `D5/S3/QuadraticForms/QuadraticCompletionFields.no_rational_completion_of_pencil`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/QuadraticCompletionFields.no_rational_completion_of_pencil` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the candidate annihilates the literal kernel, the exact mask uniqueness forces a rational entry to equal a rational translate of an irrational parameter.

**Theorem 1.12 (No nonzero rational annihilator exists).**

Lean statement: `D5/S3/QuadraticForms/QuadraticCompletionFields.no_rational_left_annihilator`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/QuadraticCompletionFields.no_rational_left_annihilator` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exchange matrix is an invertible partner permutation. A nonzero rational left annihilator would express t as a rational ratio; this needs neither positivity nor a rank bound.

**Theorem 1.13 (The rational formula is defined on the full parameter interval).**

Lean statement: `D5/S3/QuadraticForms/QuadraticCompletionFields.den_nonzero`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/QuadraticCompletionFields.den_nonzero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The explicit polynomial denominator does not vanish for 2<t<5/2.

**Theorem 1.14 (Full polynomial numerator has exact kernel action).**

Lean statement: `D5/S3/QuadraticForms/QuadraticCompletionFields.numer_kernel`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/QuadraticCompletionFields.numer_kernel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All twelve entries of the numerator action equal the prescribed negative parameter times the exchange action, identically in t.

**Theorem 1.15 (Explicit rational base pencil annihilates its exact kernel).**

Lean statement: `D5/S3/QuadraticForms/QuadraticCompletionFields.rationalBase_kernel`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/QuadraticCompletionFields.rationalBase_kernel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The symbolic numerator action and nonzero denominator give the actual relation when d=t squared is rational.

**Theorem 1.16 (All explicit irrational-parameter masks exclude rational completions).**

Lean statement: `D5/S3/QuadraticForms/QuadraticCompletionFields.rational_family_no_rational`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/QuadraticCompletionFields.rational_family_no_rational` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each irrational t in the interval with rational square d, no rational PSD matrix realizes the literal specified entries of the explicit rational base. Real PSD existence of the candidate is proved in the accompanying written congruence theorem and is not claimed native by this module.

## References

- Truth anchor: `D5/S3/QuadraticForms/QuadraticCompletionFields.conjugate_cross_zero`
- Truth anchor: `D5/S3/QuadraticForms/QuadraticCompletionFields.den_nonzero`
- Truth anchor: `D5/S3/QuadraticForms/QuadraticCompletionFields.exchange_gram`
- Truth anchor: `D5/S3/QuadraticForms/QuadraticCompletionFields.exposure_agrees`
- Truth anchor: `D5/S3/QuadraticForms/QuadraticCompletionFields.kernel_of_exposure_zero`
- Truth anchor: `D5/S3/QuadraticForms/QuadraticCompletionFields.kernel_row_nonzero`
- Truth anchor: `D5/S3/QuadraticForms/QuadraticCompletionFields.missing_entry_pencil`
- Truth anchor: `D5/S3/QuadraticForms/QuadraticCompletionFields.no_rational_completion_of_pencil`
- Truth anchor: `D5/S3/QuadraticForms/QuadraticCompletionFields.no_rational_left_annihilator`
- Truth anchor: `D5/S3/QuadraticForms/QuadraticCompletionFields.numer_kernel`
- Truth anchor: `D5/S3/QuadraticForms/QuadraticCompletionFields.pairedForm_det`
- Truth anchor: `D5/S3/QuadraticForms/QuadraticCompletionFields.rationalBase_kernel`
- Truth anchor: `D5/S3/QuadraticForms/QuadraticCompletionFields.rational_family_no_rational`
- Truth anchor: `D5/S3/QuadraticForms/QuadraticCompletionFields.specified_entry_pencil`
- Truth anchor: `D5/S3/QuadraticForms/QuadraticCompletionFields.stress_mask_zero`
- Truth anchor: `D5/S3/QuadraticForms/QuadraticCompletionFields.unique_psd_completion`
