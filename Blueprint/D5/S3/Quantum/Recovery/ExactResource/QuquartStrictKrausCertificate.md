# Sparse modular certificate for ququart SIO support independence

## Abstract

QuquartStrictKrausCertificate

A literal ninety-six-column certificate is verified by exact sparse elimination in the finite ring modulo 101. Each of 417 elementary row updates is checked by definitional equality. Ninety-six reverse pivots are cancelled by literal field-element inverses. The proof certifies injectivity of the actual selected sparse matrix without native_decide or floating arithmetic.

**Theorem 1.1 (Insertion preserves the sparse linear form).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausCertificate.insert_eval`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausCertificate.insert_eval` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact sparse row insertion updates the evaluation by the inserted coefficient times its coordinate.

**Theorem 1.2 (Sparse row subtraction preserves the corresponding linear relation).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausCertificate.combine_eval`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausCertificate.combine_eval` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The verified sparse combination represents an elementary row elimination over the exact residue ring.

**Theorem 1.3 (Every solution of the literal sparse system is zero).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausCertificate.all_variables_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausCertificate.all_variables_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The 417 exact eliminations and 96 back substitutions establish that the original 96 selected linear forms have trivial common kernel.

**Theorem 1.4 (Injectivity of the literal modular selected matrix).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausCertificate.sparseMatrix_injective`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausCertificate.sparseMatrix_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual matrix obtained from the original sparse rows has an injective multiplication map.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausCertificate.all_variables_zero`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausCertificate.combine_eval`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausCertificate.insert_eval`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausCertificate.sparseMatrix_injective`
