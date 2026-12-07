# Positive principal minors

## Abstract

Every principal minor of a nonsingular totally nonnegative matrix is positive.

**Theorem 1.1 (Principal minors of a nonsingular totally nonnegative matrix).**

$$\operatorname{det}\left(A_{I,I}\right)>0$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Veronese/PrincipalMinors.principal_minor_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let A be a real square matrix on Fin n whose ordered minors are nonnegative, and assume its determinant is nonzero. Let I be the index list of any strictly increasing map from Fin k to Fin n.

The first diagonal entry is positive by nonsingularity and the two-by-two inequalities. The Schur complement at that pivot is nonsingular and has nonnegative minors by the bordered determinant formula. Induct on size, using index reversal to retain an end pivot when omitting the first index.

**Theorem 1.2 (Strict positivity for a single changed index).**

$$A_{i,j}>0\implies\operatorname{det}\left(A_{I,J}\right)>0$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Veronese/PrincipalMinors.almost_principal_minor_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a nonsingular totally nonnegative A, take increasing lists I and J of the same size, agreeing at every position except possibly one. Let i and j be the indices at that position. Retaining a common end pivot in a Schur complement preserves the required positivity by the two-by-two minor inequalities.

**Theorem 1.3 (Primitive compounds from positive neighbors).**

$$\operatorname{Primitive}\left(Compound_{k}, A\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Veronese/PrincipalMinors.compound_primitive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume that A is a nonsingular totally nonnegative real square matrix on Fin n and that both entries between each pair of consecutive indices are positive. For every natural k ≤ n, the kth compound on the increasing k-tuples is primitive. Reduce each tuple to the least tuple one step at a time. Each such move gives a positive minor in both directions, and each positive principal minor supplies a loop.

## References

- Truth anchor: `D5/S3/Combinatorics/Veronese/PrincipalMinors.almost_principal_minor_pos`
- Truth anchor: `D5/S3/Combinatorics/Veronese/PrincipalMinors.compound_primitive`
- Truth anchor: `D5/S3/Combinatorics/Veronese/PrincipalMinors.principal_minor_pos`
