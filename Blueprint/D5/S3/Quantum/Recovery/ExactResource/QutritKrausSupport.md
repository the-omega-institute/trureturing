# Exact qutrit incoherent Kraus rank witness

## Abstract

QutritKrausSupport

Qiao et al., arXiv:2005.01083, asked whether the qutrit incoherent and strictly incoherent Kraus bounds can be tightened. The accompanying written proof establishes optimal bounds twenty-seven and twelve respectively. This native module proves the actual trace-preserving Choi witness has incoherent Kraus rank exactly twenty-seven and verifies the finite overlap structure used in both upper-bound arguments. The Choi matrix uses output-first coordinates as in the protected FiniteKraus representation. The universal upper rank reduction and the strictly incoherent lower argument remain in the accompanying written proof.

**Theorem 1.1 (Actual Hamming Hamilton cycle).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QutritKrausSupport.cycle_edges`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QutritKrausSupport.cycle_edges` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The explicit cyclic enumeration of the twenty-seven total output assignments changes exactly one coordinate at each directed edge.

**Theorem 1.2 (Two assigned coordinates determine a permutation).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QutritKrausSupport.perm_private_pair`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QutritKrausSupport.perm_private_pair` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The six literal permutation supports share no distinct pair of positions, so off-diagonal entries are private to one permutation.

**Theorem 1.3 (Actual dual kernel confines IO vectors to its twenty-seven cofactor rays).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QutritKrausSupport.actual_kernel_ray`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QutritKrausSupport.actual_kernel_ray` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The explicit Gaussian-integer dual has independent initial-column pairs, and each vector satisfying the actual incoherent condition and dual equations is a scalar multiple of a literal cofactor witness.

**Theorem 1.4 (Every IO factor of the literal Choi matrix is an exposed ray).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QutritKrausSupport.choi_factors_are_witness_rays`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QutritKrausSupport.choi_factors_are_witness_rays` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two linear evaluations of the actual Choi matrix force a zero sum of nonnegative squared norms in every finite incoherent decomposition, proving each factor lies in the actual dual kernel.

**Theorem 1.5 (Exact modular independence certificate).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QutritKrausSupport.certificate_inv_mod`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QutritKrausSupport.certificate_inv_mod` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The integer matrix of twenty-seven selected real Choi entries has an explicit left inverse modulo 101, verified by kernel reduction without native decision axioms.

**Theorem 1.6 (Unique real mixture of the literal rays).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QutritKrausSupport.mix_injective`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QutritKrausSupport.mix_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The modular certificate transfers to a nonzero integer and real determinant, forcing injectivity of the actual weighted Choi mixture.

**Theorem 1.7 (Exact rational output marginal).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QutritKrausSupport.actualChoi_trace`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QutritKrausSupport.actualChoi_trace` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual weighted Choi matrix has the stated positive rational diagonal output marginal. Its real and imaginary entries are exact integer-sum certificates with a shared denominator.

**Theorem 1.8 (Normalized Choi is trace preserving).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QutritKrausSupport.normalized_trace`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QutritKrausSupport.normalized_trace` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The invertible positive input-diagonal congruence produces exactly the identity output trace.

**Theorem 1.9 (A literal twenty-seven-factor incoherent Kraus representation exists).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QutritKrausSupport.normalized_exists`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QutritKrausSupport.normalized_exists` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The explicit square-root-weighted cofactor vectors, scaled by the input normalization, provide a finite Choi Gram representation by twenty-seven incoherent factors.

**Theorem 1.10 (No shorter incoherent Kraus representation of this physical witness).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QutritKrausSupport.normalized_io_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QutritKrausSupport.normalized_io_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every finite incoherent factorization of the exact normalized Choi matrix has at least twenty-seven factors. The proof uses all actual exposed rays, their unique positive mixture, and invertible input unscaling.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QutritKrausSupport.actualChoi_trace`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QutritKrausSupport.actual_kernel_ray`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QutritKrausSupport.certificate_inv_mod`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QutritKrausSupport.choi_factors_are_witness_rays`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QutritKrausSupport.cycle_edges`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QutritKrausSupport.mix_injective`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QutritKrausSupport.normalized_exists`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QutritKrausSupport.normalized_io_lower`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QutritKrausSupport.normalized_trace`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QutritKrausSupport.perm_private_pair`
