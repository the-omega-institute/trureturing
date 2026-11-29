# Weight-twelve Casimir vacuum projection at central charge 48

## Abstract

Weight-twelve Casimir vacuum projection at central charge 48

The Casimir Ward calculation and rational coordinates are due to lexa-ms in the c=48 research checkpoint d4bd775d9401ff077706315ede318025a6cf04b7, C48CasimirTrace.lean. The primary commutator and translation identity come from C48MixedPrimaryTrace.lean, and the bounded word enumeration comes from C48VacuumWordTrace.lean at the same checkpoint. The lower Gram blocks and the residual primarity argument come from C48CasimirTrace.lean at c4fe17a12b08ed8ba60ea990a1d7e621c1af435d.

Work over ℂ with the central-charge-48 Virasoro relations and the lower-grade hypotheses of C48LowerPairTrace, including a symmetric complex bilinear form normalized on the vacuum. Grade one vanishes. The image of P is the grade-three primary summand and L₀ acts on it by 3. Translation is L₋₁. The form pulls back to the nondegenerate form s on P, sends L₋ᵣ to Lᵣ under adjunction, and sends the jth mode of an embedded primary to minus its (4−j)th mode.

**Theorem 1.1 (Primary Virasoro mode commutator).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.primary_commutator`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.primary_commutator` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a highest-weight state of weight h whose mode zero under the conformal state is translation, commuting Lₘ past its mode j gives ((m+1)(h−1)−j) times its mode m+j.

**Theorem 1.2 (Modes of a translated state).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.translation_mode_of_conformal`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.translation_mode_of_conformal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When the conformal mode at index zero is translation, the nth mode of a translated state is −n times mode n−1 of the original state.

**Definition 1.3 (Ordered vacuum words below weight twelve).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.lowerVacuumWords`

*Formalization.* `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.lowerVacuumWords` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Enumerate the lists with entries at least two and length at most five summing to n, then retain the weakly decreasing lists. The weight n ranges from zero through eleven.

**Definition 1.4 (An indexed lower vacuum word).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.lowerVacuumWord`

*Formalization.* `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.lowerVacuumWord` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Take the word at the specified index in the ordered list of vacuum words of weight n below twelve.

**Theorem 1.5 (Entries of an indexed lower word).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.lower_word_valid`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.lower_word_valid` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every Virasoro index in a lower vacuum word is strictly greater than one.

**Theorem 1.6 (Weight of an indexed lower word).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.lower_word_weight`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.lower_word_weight` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The sum of the indices in each indexed vacuum word of weight n below twelve is n.

**Theorem 1.7 (Spanning words below weight twelve).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.descendantLevel_lower_eq_word_span`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.descendantLevel_lower_eq_word_span` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the Virasoro relations, the full vacuum descendant level of weight n below twelve is the complex span of its indexed ordered words.

**Theorem 1.8 (Ward evaluation of a vacuum Gram entry).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.vacuumWord_pair_word`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.vacuumWord_pair_word` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a left vacuum word and a right vacuum word whose entries exceed one, the invariant pairing equals their integral vacuum Gram entry under the normalized symmetric form and Virasoro adjoint.

**Theorem 1.9 (Virasoro action on a vacuum level).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.vacuum_mode_mem_descendantLevel`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.vacuum_mode_mem_descendantLevel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The mode Lₘ maps the weight-n vacuum descendant level into the vacuum level of weight n−m.

**Theorem 1.10 (Positive Virasoro action on ordinary Casimirs).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.virasoro_casimir`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.virasoro_casimir` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For integers n and m with m>0, Lₘ takes the ordinary Casimir Cₙ to (n+2m−3)Cₙ₋ₘ. In each dual-basis summand the positive mode kills the dual primary, leaving the primary commutator against mode 5−n.

**Theorem 1.11 (The weight-zero Casimir).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.casimir_zero`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.casimir_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At weight zero the Casimir is minus the size of the chosen basis times the vacuum. The primary adjoint turns mode 5 into minus the creation mode, and each dual-basis term pairs to −1.

**Theorem 1.12 (Ward pairings with vacuum descendants).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.vacuumWord_pair_casimir`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.vacuumWord_pair_casimir` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a word of positive integers, transfer its negative Virasoro modes across the form in reverse order. Acting on the Casimir whose weight is the sum of the word gives the product of Ward coefficients times the weight-zero Casimir. Pairing with the normalized vacuum gives the corresponding Gram right-hand side.

**Definition 1.13 (The twenty-one words at weight twelve).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.vacuumWordTwelve`

*Formalization.* `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.vacuumWordTwelve` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Index the descending partitions of twelve into parts at least two by Fin 21, in the order used for rows and columns of the Gram matrix.

**Definition 1.14 (Rational projection coordinates).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.vacuumCoeffTwelve`

*Formalization.* `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.vacuumCoeffTwelve` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The twenty-one rational coordinates solve the vacuum Gram system for a primary basis of size 42,987,519. The right-hand side is −42,987,519 times the weight-three Ward factor for each word.

**Theorem 1.15 (Spanning the weight-twelve vacuum level).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.descendantLevel_twelve_eq_word_span`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.descendantLevel_twelve_eq_word_span` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The partition words span the full weight-twelve Virasoro vacuum descendant level. The word ordering theorem reduces to descending words with parts at least two, and a finite check covers all such words of sum twelve.

**Definition 1.16 (The vacuum projection vector).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.vacuumProjectionTwelve`

*Formalization.* `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.vacuumProjectionTwelve` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Form the linear combination of vacuum words with the rational projection coordinates embedded in ℂ.

**Definition 1.17 (The Casimir residual).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.casimirResidualTwelve`

*Formalization.* `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.casimirResidualTwelve` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Subtract the vacuum projection vector from the ordinary weight-twelve Casimir.

**Theorem 1.18 (Nondegeneracy of the weight-twelve vacuum form).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.vacuumLevel_twelve_nondegenerate`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.vacuumLevel_twelve_nondegenerate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The 21 by 21 Gram matrix has nonzero rational elimination pivots. The elimination proof gives a trivial kernel over ℂ. The Ward matrix agrees with the bilinear form on the spanning words, so the restricted form on the full vacuum level is nondegenerate.

**Theorem 1.19 (Orthogonal vacuum projection of the weight-twelve Casimir).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.casimirTwelve_vacuumProjection`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.casimirTwelve_vacuumProjection` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a primary basis of size 42,987,519, the projection vector is in the full weight-twelve vacuum level and the Casimir residual pairs to zero with that level. The exact row identities equate the projection and Casimir pairings on each spanning word. Nondegeneracy gives uniqueness of the projection.

**Theorem 1.20 (Invariant bilinear square of the vacuum projection).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.vacuumProjectionTwelve_square`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.vacuumProjectionTwelve_square` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Pair the projection with itself by multiplying each rational coordinate by the corresponding Ward right-hand side and summing. This gives exactly 4863602296470227101155 / 3685616 for the vacuum projection vector.

**Theorem 1.21 (Weight-twelve zero-mode trace defect).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.weightTwelve_trace_sub_vacuum`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.weightTwelve_trace_sub_vacuum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a primary basis of size 42,987,519 with injective embedding, let x have weight twelve and let v lie in the weight-twelve vacuum level with x−v orthogonal to that level. The actual grade-three zero-mode trace at x minus that at v equals minus the pairing of the weight-twelve Casimir residual with x. Orthogonality kills the vacuum diagonal on x−v, and the even Casimir sign gives the minus sign.

**Theorem 1.22 (Nondegeneracy below weight twelve).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.vacuumLevel_nondegenerate_below_twelve`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.vacuumLevel_nondegenerate_below_twelve` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every integer n from zero through eleven, the normalized symmetric form with the Virasoro adjoint is nondegenerate on the weight-n vacuum descendant level. The descending partitions of n into parts at least two span the level. The rational Gram blocks have nonzero pivots, and the same elimination proof gives a trivial kernel over ℂ.

**Theorem 1.23 (Lower Casimir membership under an 11-design).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.casimir_mem_vacuum_below_twelve`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.casimir_mem_vacuum_below_twelve` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume that the primary embedding is injective, grade three is an ordinary conformal 11-design, and the ambient grades four through eleven are finite dimensional with nondegenerate restricted forms. Every nonnegative Casimir of weight below twelve belongs to its vacuum level. The trace identity gives membership in weights four through eleven. The vacuum and conformal lines and the vanishing of grade one give weights zero through two, and L₁ applied to C₄ gives 3C₃.

**Theorem 1.24 (Positive modes annihilate the residual).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.casimirResidualTwelve_primary`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.casimirResidualTwelve_primary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a primary basis of size 42,987,519, suppose that all nonnegative lower Casimirs belong to their vacuum levels and all those levels have nondegenerate restricted forms. The residual lies in grade twelve. For 1 ≤ m ≤ 12, its Lₘ image lies in the weight-(12−m) vacuum level by the Ward identity. Adjointness against that level tests the residual against weight-twelve vacuum descendants, so orthogonality and nondegeneracy kill the image. For m > 12, the negative grade vanishes.

**Theorem 1.25 (The weight-twelve primary condition under an 11-design).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.casimirResidualTwelve_primary_of_trace_design`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.casimirResidualTwelve_primary_of_trace_design` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A primary basis of size 42,987,519, an injective primary embedding, the ordinary grade-three conformal 11-design, and finite-dimensional nondegenerate ambient grades four through eleven give the hypotheses of positive-mode annihilation. The residual lies in grade twelve and is killed by every positive Virasoro mode. The primary commutator gives L₀ eigenweight twelve on the Casimir, and the Virasoro commutator gives the same eigenweight on its vacuum projection.

## References

- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.casimirResidualTwelve`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.casimirResidualTwelve_primary`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.casimirResidualTwelve_primary_of_trace_design`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.casimirTwelve_vacuumProjection`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.casimir_mem_vacuum_below_twelve`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.casimir_zero`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.descendantLevel_lower_eq_word_span`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.descendantLevel_twelve_eq_word_span`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.lowerVacuumWord`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.lowerVacuumWords`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.lower_word_valid`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.lower_word_weight`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.primary_commutator`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.translation_mode_of_conformal`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.vacuumCoeffTwelve`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.vacuumLevel_nondegenerate_below_twelve`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.vacuumLevel_twelve_nondegenerate`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.vacuumProjectionTwelve`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.vacuumProjectionTwelve_square`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.vacuumWordTwelve`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.vacuumWord_pair_casimir`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.vacuumWord_pair_word`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.vacuum_mode_mem_descendantLevel`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.virasoro_casimir`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.weightTwelve_trace_sub_vacuum`
- Dependency: [D5/S3/VertexAlgebra/StateField/C48CasimirTrace](C48CasimirTrace.md)
- Dependency: [D5/S3/VertexAlgebra/StateField/C48VacuumWordTrace](C48VacuumWordTrace.md)
