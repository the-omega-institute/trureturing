# Rational Schur pivot certificate

## Abstract

Exact recursive rational Schur pivot acceptance is equivalent to positive definiteness over the reals.

**Theorem 1.1 (Recursive acceptance and real positive definiteness).**

Lean statement: `D5/S3/QuadraticForms/RationalSchurPivots.check_iff_posDef`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/RationalSchurPivots.check_iff_posDef` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a symmetric rational square matrix, recursively test the first diagonal entry for strict positivity. On success, take its rational scalar-pivot Schur complement on the remaining coordinates and continue. The empty matrix accepts. The theorem identifies exact acceptance with positive definiteness of the matrix whose entries have been cast to real numbers.

Complete the square at the first positive pivot. For necessity choose the first variable so that the completed square vanishes. For sufficiency use the strictly positive Schur form when the tail vector is nonzero, and the positive first pivot when only the first variable is nonzero. Symmetry and real casting are preserved by the update. Induction then proves both implications.

The three-standing quartic experiment #2631 applies this recurrence to thirteen symmetric rational Bernstein control Gram matrices, with 273 positive pivots verified by its exact rational replay. The general theorem supplies the inference from a successful pivot check to real positive definiteness.

## References

- Truth anchor: `D5/S3/QuadraticForms/RationalSchurPivots.check_iff_posDef`
