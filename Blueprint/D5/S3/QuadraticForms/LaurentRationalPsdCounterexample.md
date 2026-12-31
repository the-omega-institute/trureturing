# Laurent rational PSD completion counterexample

## Abstract

LaurentRationalPsdCounterexample

Laurent, Polynomial instances of the positive semidefinite and Euclidean distance matrix completion problems, SIAM Journal on Matrix Analysis and Applications 22 (2000), Section 1.3, asks whether a rational partial matrix admitting a real PSD completion always admits a rational completion. The present literal nine-vertex integer partial matrix refutes this unrestricted entry-completion question. Every unknown entry is forced by exact auxiliary Gram relations and positive semidefinite quadratic tests; the unique real completion exists and requires the positive square root of five. This is a matrix-entry completion theorem, not a fixed-rank or completely positive factorization claim.

**Theorem 1.1 (Every PSD completion is on the literal affine line).**

Lean statement: `D5/S3/QuadraticForms/LaurentRationalPsdCounterexample.completion_line`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/LaurentRationalPsdCounterexample.completion_line` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal 35 integer restrictions force three auxiliary difference vectors to have zero quadratic form. Positive semidefiniteness makes them genuine kernel vectors. Their coordinate equations fix all ten unknown entries as affine functions of the first missing entry.

**Theorem 1.2 (PSD forces the irrational parameter).**

Lean statement: `D5/S3/QuadraticForms/LaurentRationalPsdCounterexample.full_parameter`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/LaurentRationalPsdCounterexample.full_parameter` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first two coordinates and two actual lower plus-pair test vectors yield the two opposite determinant bounds. They force the first missing entry to equal the positive square root of five.

**Theorem 1.3 (Every point on the line obeys the specified entries).**

Lean statement: `D5/S3/QuadraticForms/LaurentRationalPsdCounterexample.full_agrees`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/LaurentRationalPsdCounterexample.full_agrees` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Finite index inspection proves that every literal prescribed integer position agrees with the full affine matrix.

**Theorem 1.4 (Exact real PSD witness).**

Lean statement: `D5/S3/QuadraticForms/LaurentRationalPsdCounterexample.full_sqrt_psd`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/LaurentRationalPsdCounterexample.full_sqrt_psd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The explicit nine-row, four-column real factor gives the full affine matrix at the square root of five, including all auxiliary rows, as an actual Gram.

**Theorem 1.5 (Unique actual real PSD completion).**

Lean statement: `D5/S3/QuadraticForms/LaurentRationalPsdCounterexample.unique_psd_completion`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/LaurentRationalPsdCounterexample.unique_psd_completion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The zero-norm kernel equations and exact determinant bounds show that any real positive semidefinite completion equals the specified full matrix at the square root of five.

**Theorem 1.6 (There exists a real PSD completion).**

Lean statement: `D5/S3/QuadraticForms/LaurentRationalPsdCounterexample.exists_psd_completion`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/LaurentRationalPsdCounterexample.exists_psd_completion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The explicit factor witness and literal entry agreement furnish the real completion existential.

**Theorem 1.7 (No rational PSD completion of any rank).**

Lean statement: `D5/S3/QuadraticForms/LaurentRationalPsdCounterexample.no_rational_completion`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/LaurentRationalPsdCounterexample.no_rational_completion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Casting any rational matrix entrywise into the reals would produce the unique completion, forcing a rational entry to equal the irrational square root of five. No factor width or rank premise is imposed.

## References

- Truth anchor: `D5/S3/QuadraticForms/LaurentRationalPsdCounterexample.completion_line`
- Truth anchor: `D5/S3/QuadraticForms/LaurentRationalPsdCounterexample.exists_psd_completion`
- Truth anchor: `D5/S3/QuadraticForms/LaurentRationalPsdCounterexample.full_agrees`
- Truth anchor: `D5/S3/QuadraticForms/LaurentRationalPsdCounterexample.full_parameter`
- Truth anchor: `D5/S3/QuadraticForms/LaurentRationalPsdCounterexample.full_sqrt_psd`
- Truth anchor: `D5/S3/QuadraticForms/LaurentRationalPsdCounterexample.no_rational_completion`
- Truth anchor: `D5/S3/QuadraticForms/LaurentRationalPsdCounterexample.unique_psd_completion`
