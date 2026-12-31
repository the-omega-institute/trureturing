# Sharp ququart strictly incoherent Kraus lower bound

## Abstract

QuquartStrictKrausLower

A specific Gaussian-integer dual and two Cramer vectors on each of the twenty-four permutation supports define an actual normalized Choi matrix. Its every finite strictly incoherent representation requires at least forty-eight nonzero-factor positions. Exact independent block coefficients are certified by the companion modular elimination.

**Theorem 1.1 (Literal Gaussian dual pair minors are nonzero).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausLower.pair_nonzero`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausLower.pair_nonzero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two-row complex dual has nonzero determinant on every pair of distinct physical coordinates.

**Theorem 1.2 (Actual permutation kernel is spanned by the two Cramer vectors).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausLower.kernel_span`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausLower.kernel_span` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every vector in the dual kernel supported on a given permutation has an explicit two-vector linear expression.

**Theorem 1.3 (All strict representations of the literal Choi use these permutation kernels).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausLower.choi_factors_span`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausLower.choi_factors_span` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Zero dual energy forces every actual strict Kraus vector into one of the twenty-four Cramer kernels.

**Theorem 1.4 (The actual Hermitian support coefficients equal the verified modular matrix).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausLower.certificate_map`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausLower.certificate_map` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The selected real and imaginary entries of the literal outer-product bases agree with the exact sparse certificate after reduction modulo 101.

**Theorem 1.5 (The actual Hermitian block coefficient map is injective).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausLower.mix_injective`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausLower.mix_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Modular injectivity implies an invertible real minor of the literal Hermitian matrix bases, giving exact uniqueness of all block coefficients.

**Theorem 1.6 (Every raw strict factorization requires at least forty-eight positions).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausLower.actualChoi_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausLower.actualChoi_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each of the twenty-four forced rank-two kernel blocks needs two factors.

**Theorem 1.7 (Actual normalized Choi has identity output trace).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausLower.normalized_trace`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausLower.normalized_trace` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact integer trace data and invertible input diagonal scaling establish trace preservation.

**Theorem 1.8 (The literal normalized witness admits forty-eight strict factors).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausLower.normalized_exists`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausLower.normalized_exists` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The forty-eight actual Gaussian-integer kernel factors are normalized by the exact input diagonal.

**Theorem 1.9 (Sharp lower bound survives actual trace normalization).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausLower.normalized_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausLower.normalized_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every finite strictly incoherent representation of the normalized Choi has at least forty-eight factors.

**Theorem 1.10 (The actual sharp witness is positive semidefinite).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausLower.normalized_psd`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausLower.normalized_psd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual strict Gram decomposition proves Choi positivity.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausLower.actualChoi_lower`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausLower.certificate_map`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausLower.choi_factors_span`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausLower.kernel_span`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausLower.mix_injective`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausLower.normalized_exists`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausLower.normalized_lower`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausLower.normalized_psd`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausLower.normalized_trace`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausLower.pair_nonzero`
- Dependency: [D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausCertificate](QuquartStrictKrausCertificate.md)
- Dependency: [D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausUpper](QuquartStrictKrausUpper.md)
