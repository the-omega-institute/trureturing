# Principal minors and compounds of determining blocks

## Abstract

Veronese determining matrices have positive principal minors and primitive compounds.

**Theorem 1.1 (Strict positivity of principal minors).**

$$\operatorname{det}\left(U_{I,I}\right)>0$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Veronese/PositiveBlock.determiningMatrix_principal_minor_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let b ≥ 1 be a natural base and take m=n+1. Knot deletion gives total nonnegativity of the full matrix. Its determinant is the product of the dilation factors. For any tail U and strictly increasing list I of its indices, composing I with the tail embedding makes its principal minor a principal minor of the nonsingular full matrix.

**Theorem 1.2 (Every compound is primitive).**

$$b\geq2\land k\leq\operatorname{size}\left(U\right)\implies\operatorname{Primitive}\left(Compound_{k}, U\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Veronese/PositiveBlock.determiningMatrix_compound_primitive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For b ≥ 2 and m=n+1, the kth compound of U has nonnegative entries, positive diagonal entries, and positive transitions for any collision-free move of one selected index to an adjacent index. Increasing k-tuples therefore communicate by moves through the first k indices. The positive diagonal permits a common walk length, giving a positive power.

## References

- Truth anchor: `D5/S3/Combinatorics/Veronese/PositiveBlock.determiningMatrix_compound_primitive`
- Truth anchor: `D5/S3/Combinatorics/Veronese/PositiveBlock.determiningMatrix_principal_minor_pos`
- Dependency: [D5/S3/Combinatorics/Veronese/Dilation](Dilation.md)
- Dependency: [D5/S3/Combinatorics/Veronese/KnotDeletion](KnotDeletion.md)
- Dependency: [D5/S3/Combinatorics/Veronese/PrincipalMinors](PrincipalMinors.md)
