# Weight-twelve Casimir vacuum projection at central charge 48

## Abstract

Weight-twelve Casimir vacuum projection at central charge 48

The Casimir Ward calculation and rational coordinates are due to lexa-ms in the c=48 research checkpoint d4bd775d9401ff077706315ede318025a6cf04b7, C48CasimirTrace.lean. The primary commutator and translation identity come from C48MixedPrimaryTrace.lean, and the bounded word enumeration comes from C48VacuumWordTrace.lean at the same checkpoint.

Work over ℂ with the central-charge-48 Virasoro relations and the lower-grade hypotheses of C48LowerPairTrace, including a symmetric complex bilinear form normalized on the vacuum. Grade one vanishes. The image of P is the grade-three primary summand and L₀ acts on it by 3. Translation is L₋₁. The form pulls back to the nondegenerate form s on P, sends L₋ᵣ to Lᵣ under adjunction, and sends the jth mode of an embedded primary to minus its (4−j)th mode.

**Theorem 1.1 (Positive Virasoro action on ordinary Casimirs).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.virasoro_casimir`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.virasoro_casimir` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For integers n and m with m>0, Lₘ takes the ordinary Casimir Cₙ to (n+2m−3)Cₙ₋ₘ. In each dual-basis summand the positive mode kills the dual primary, leaving the primary commutator against mode 5−n.

**Theorem 1.2 (The weight-zero Casimir).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.casimir_zero`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.casimir_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At weight zero the Casimir is minus the size of the chosen basis times the vacuum. The primary adjoint turns mode 5 into minus the creation mode, and each dual-basis term pairs to −1.

**Theorem 1.3 (Ward pairings with vacuum descendants).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.vacuumWord_pair_casimir`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.vacuumWord_pair_casimir` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a word of positive integers, transfer its negative Virasoro modes across the form in reverse order. Acting on the Casimir whose weight is the sum of the word gives the product of Ward coefficients times the weight-zero Casimir. Pairing with the normalized vacuum gives the corresponding Gram right-hand side.

**Definition 1.4 (The twenty-one words at weight twelve).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.vacuumWordTwelve`

*Formalization.* `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.vacuumWordTwelve` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Index the descending partitions of twelve into parts at least two by Fin 21, in the order used for rows and columns of the Gram matrix.

**Definition 1.5 (Rational projection coordinates).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.vacuumCoeffTwelve`

*Formalization.* `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.vacuumCoeffTwelve` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The twenty-one rational coordinates solve the vacuum Gram system for a primary basis of size 42,987,519. The right-hand side is −42,987,519 times the weight-three Ward factor for each word.

**Theorem 1.6 (Spanning the weight-twelve vacuum level).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.descendantLevel_twelve_eq_word_span`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.descendantLevel_twelve_eq_word_span` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The partition words span the full weight-twelve Virasoro vacuum descendant level. The word ordering theorem reduces to descending words with parts at least two, and a finite check covers all such words of sum twelve.

**Definition 1.7 (The vacuum projection vector).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.vacuumProjectionTwelve`

*Formalization.* `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.vacuumProjectionTwelve` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Form the linear combination of vacuum words with the rational projection coordinates embedded in ℂ.

**Definition 1.8 (The Casimir residual).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.casimirResidualTwelve`

*Formalization.* `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.casimirResidualTwelve` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Subtract the vacuum projection vector from the ordinary weight-twelve Casimir.

**Theorem 1.9 (Nondegeneracy of the weight-twelve vacuum form).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.vacuumLevel_twelve_nondegenerate`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.vacuumLevel_twelve_nondegenerate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The 21 by 21 Gram matrix has nonzero rational elimination pivots. The elimination proof gives a trivial kernel over ℂ. The Ward matrix agrees with the bilinear form on the spanning words, so the restricted form on the full vacuum level is nondegenerate.

**Theorem 1.10 (Orthogonal vacuum projection of the weight-twelve Casimir).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.casimirTwelve_vacuumProjection`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.casimirTwelve_vacuumProjection` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a primary basis of size 42,987,519, the projection vector is in the full weight-twelve vacuum level and the Casimir residual pairs to zero with that level. The exact row identities equate the projection and Casimir pairings on each spanning word. Nondegeneracy gives uniqueness of the projection.

**Theorem 1.11 (Invariant bilinear square of the vacuum projection).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.vacuumProjectionTwelve_square`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.vacuumProjectionTwelve_square` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Pair the projection with itself by multiplying each rational coordinate by the corresponding Ward right-hand side and summing. This gives exactly 4863602296470227101155 / 3685616 for the vacuum projection vector.

## References

- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.casimirResidualTwelve`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.casimirTwelve_vacuumProjection`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.casimir_zero`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.descendantLevel_twelve_eq_word_span`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.vacuumCoeffTwelve`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.vacuumLevel_twelve_nondegenerate`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.vacuumProjectionTwelve`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.vacuumProjectionTwelve_square`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.vacuumWordTwelve`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.vacuumWord_pair_casimir`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.virasoro_casimir`
- Dependency: [D5/S3/VertexAlgebra/StateField/C48CasimirTrace](C48CasimirTrace.md)
- Dependency: [D5/S3/VertexAlgebra/StateField/C48VacuumWordTrace](C48VacuumWordTrace.md)
