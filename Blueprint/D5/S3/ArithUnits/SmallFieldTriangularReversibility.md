# Triangular reversibility over the two smallest fields

## Abstract

Six-periodic witnesses to the two small-field cases of triangular reversibility.

**Definition 1.1 (Six-periodic triangular reversal in the column-finite group).**

Lean statement: `D5/S3/ArithUnits/SmallFieldTriangularReversibility.SixPeriodicReversal`

*Formalization.* `D5/S3/ArithUnits/SmallFieldTriangularReversibility.SixPeriodicReversal` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Pham The Nhan (2026). *Infinite lower triangular matrices that are similar to their inverses but are not products of two involutions*. DOI: [10.48550/arxiv.2611.31887](https://doi.org/10.48550/arxiv.2611.31887). URL: <https://arxiv.org/abs/2611.31887v1>.

*Commentary.*

Let V be the finitely supported sequences over F indexed by the natural numbers. A and P are F-linear automorphisms of V. For either automorphism M, the entry at row i and column j is coordinate i of M applied to the jth standard basis vector. Both entries vanish whenever i < j, and the diagonal entries of A are one. Adding six to both indices leaves each entry of each matrix unchanged. Conjugating A by P gives its inverse. For every pair B and C of F-linear automorphisms of V with B² = C² = 1, their product differs from A. These quantifiers include the full group, and all automorphisms and their inverses act on the finitely supported sequences. Adding one to a coordinate index gives the positive indexing used in the paper.

**Theorem 1.2 (The cases over F₂ and F₃).**

$$\operatorname{SixPeriodicReversal}\left(\operatorname{ZMod}\left(2\right)\right) \land \operatorname{SixPeriodicReversal}\left(\operatorname{ZMod}\left(3\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/ArithUnits/SmallFieldTriangularReversibility.result` (`✓ std3`). ∎

*Resolves.* `Problems/nhan-2026-small-field-triangular-reversibility` (proved) by `D5/S3/ArithUnits/SmallFieldTriangularReversibility.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"nhan-2026-small-field-triangular-reversibility","declaration_gid":"D5/S3/ArithUnits/SmallFieldTriangularReversibility.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Pham The Nhan (2026). *Infinite lower triangular matrices that are similar to their inverses but are not products of two involutions*. DOI: [10.48550/arxiv.2611.31887](https://doi.org/10.48550/arxiv.2611.31887). URL: <https://arxiv.org/abs/2611.31887v1>.

*Commentary.*

The paragraph immediately after Theorem A on printed p. 2 says that the theorem “applies over every field with at least four elements, including all algebraically closed fields, but leaves the cases F₂ and F₃ open.”

Write x = t² and identify the Laurent space with two coordinates over F[x,x⁻¹]. Use u = x over F₂ and u = x − 1 over F₃. The two-by-two Laurent operator and its inverse sum to a scalar. Commutation with that scalar makes every F-linear reverser Laurent-linear. The determinant of an invertible commuting matrix cannot have x-exponent −1 or 1. An involutory reverser composed with the inverse of multiplication by t would give a commuting matrix with determinant of exponent −1.

Put w = u²x − (u − 1)², f = ut + (u − 1), and h = w/x. The ordered basis consists of hᵏ times the block (1,t,t²,f,tf,t²f), in order for k = 0,1,… . The operators commute with multiplication by h, which shifts the basis six positions. The field-specific first blocks give lower triangularity and unit diagonal for A. The reverser is multiplication by t⁷ over F₂ and by t¹³ over F₃. Four-periodicity in these two fields remains open.

## References

- Truth anchor: `D5/S3/ArithUnits/SmallFieldTriangularReversibility.SixPeriodicReversal`
- Truth anchor: `D5/S3/ArithUnits/SmallFieldTriangularReversibility.result`
- Dependency: [D5/S3/ArithUnits/LaurentBlockBasis](LaurentBlockBasis.md)
- Dependency: [D5/S3/ArithUnits/LaurentScalarRigidity](LaurentScalarRigidity.md)
