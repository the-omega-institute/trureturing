# The conditional cubic trace in the weight-nine channel at central charge 48

## Abstract

The conditional cubic trace in the weight-nine channel at central charge 48

The Casimir reductions use the central-charge-48 Virasoro relations, the normalized symmetric bilinear form and lower-grade hypotheses, and zero grade one. The grade-three primary embedding iP is injective and pulls the ambient form back to the nondegenerate form on a primary space with a basis of size 42,987,519. Translation is L₋₁, the embedded primaries have L₀ eigenvalue three, and the form has the Virasoro and signed weight-three mode adjoints. The assembled identity assumes a grade-three conformal 11-design, finite-dimensional natural grades, and nondegenerate restricted forms in grades four through eleven.

Let K be the ordinary weight-twelve Casimir minus its vacuum projection, as defined in `D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection`. The level-six calculation uses the eleven-by-eleven Gram system at highest weight three. Transferring each left word across the form gives its positive Virasoro word. The rational dual solves the Gram equations for the mode-five Ward functional, and its pairing with the weight-five Ward column gives 200616744/28165055675. This multiplies the derivative trace defect to give the level-six contribution to the cubic trace.

**Definition 1.1 (The ordinary cubic trace).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48WeightNinePrimaryTrace.cubicTrace`

*Formalization.* `D5/S3/VertexAlgebra/StateField/C48WeightNinePrimaryTrace.cubicTrace` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a grade-three state a and grade-five states s and r, take the trace on grade three of the ordered cubic expression a₂[s₄,r₄].

**Definition 1.2 (The unshifted lower insertions).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48WeightNinePrimaryTrace.lowerUnshifted`

*Formalization.* `D5/S3/VertexAlgebra/StateField/C48WeightNinePrimaryTrace.lowerUnshifted` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For j from zero through four and i from zero through two, apply the supplied readout to a with mode i−1 acting on s with mode j acting on r, at insertion weight 12−j−i. Multiply by the binomial coefficients choosing j from four and i from two, and sum over pairs other than (0, 0).

**Definition 1.3 (The torus lowering correction).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48WeightNinePrimaryTrace.loweringCorrection`

*Formalization.* `D5/S3/VertexAlgebra/StateField/C48WeightNinePrimaryTrace.loweringCorrection` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Sum the signed torus corrections with insertion weights 11−j−k over the five commutator terms and the finite lowering ranges.

**Theorem 1.4 (Cubic trace reduction).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48WeightNinePrimaryTrace.cubicTrace_eq`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48WeightNinePrimaryTrace.cubicTrace_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For homogeneous inputs of grades three, five and five in finite-dimensional natural grades, the cubic trace equals the weight-twelve zero-mode trace of a₋₁(s₀r) plus the unshifted lower zero-mode traces minus the torus lowering correction. Borcherds commutation and the torus identity give coefficient one for the top insertion.

**Theorem 1.5 (Cubic trace under the grade-three design).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48WeightNinePrimaryTrace.cubicTrace_eq_of_trace_design`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48WeightNinePrimaryTrace.cubicTrace_eq_of_trace_design` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The 11-design replaces each unshifted lower insertion trace by the trace of its vacuum projection. Split the top weight-twelve insertion into its projection and the difference from that projection. Both weight-twelve traces occur, and the torus correction is subtracted as before.

**Theorem 1.6 (Mixed trace and projection vanish).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48WeightNinePrimaryTrace.mixed_weightTwelve_trace_and_projection_zero`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48WeightNinePrimaryTrace.mixed_weightTwelve_trace_and_projection_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For an embedded weight-three primary a and a grade-k state x with 4≤k≤8, assume L₀ eigenvalue k, positive-mode annihilation, and the signed adjoint pairing of mode n with mode 2k−2−n and sign (−1)ᵏ for x. Both the grade-three zero-mode trace at weight twelve and the design projection of a with mode k−10 acting on x are zero.

**Theorem 1.7 (The weight-twelve derivative trace defect).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48WeightNinePrimaryTrace.weightTwelve_derivative_defect`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48WeightNinePrimaryTrace.weightTwelve_derivative_defect` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For two embedded grade-three primaries a and p, take the insertion a₋₇p. Its grade-three zero-mode trace at weight twelve minus the trace of its vacuum projection is −392718750/83156711 times the pairing of a and p. This calculation needs finite-dimensional grade eleven with nondegenerate form there.

**Theorem 1.8 (Mixed lower-family Casimir pairing vanishes).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48WeightNinePrimaryTrace.casimir_mode_five_eq_zero_on_mixed_level`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48WeightNinePrimaryTrace.casimir_mode_five_eq_zero_on_mixed_level` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the same grade, eigenvalue, highest-weight and signed adjunction hypotheses on x of weight k from four through eight, a₅K pairs to zero with the entire level-(9−k) Virasoro descendant subspace of x.

**Theorem 1.9 (Vacuum-level Casimir pairing vanishes).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48WeightNinePrimaryTrace.casimir_mode_five_eq_zero_on_vacuum_level`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48WeightNinePrimaryTrace.casimir_mode_five_eq_zero_on_vacuum_level` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The vector a₅K pairs to zero with the entire level-nine Virasoro descendant subspace of the vacuum. The creation mode gives a translation derivative, which pairs to zero with K by Virasoro adjunction.

**Definition 1.10 (The eleven level-six Virasoro words).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48WeightNinePrimaryTrace.levelSixWord`

*Formalization.* `D5/S3/VertexAlgebra/StateField/C48WeightNinePrimaryTrace.levelSixWord` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Index the eleven ordered positive Virasoro words whose entries sum to six, including the words with entries equal to one.

**Theorem 1.11 (The conditional weight-nine cubic trace identity).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48WeightNinePrimaryTrace.cubicTrace_eq_of_weightNine_decomposition`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48WeightNinePrimaryTrace.cubicTrace_eq_of_weightNine_decomposition` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take grade-five states s and r killed by every positive Virasoro mode, with L₀s=5s. Supply an equality expressing s₀r as the sum of a grade-nine primary q of L₀ eigenvalue nine, one embedded grade-three primary descendant for each of the eleven level-six words, a vacuum level-nine descendant, and a finite sum of level-(9−k) lower-family descendants with the mixed-primary hypotheses above. Supply orthogonality of every level-six test descendant of iP(a) to the combined vacuum and lower-family remainder. Positive-mode annihilation gives the test orthogonality to q. Supply the scalar vacuum readout equating the projected top trace plus the unshifted projected lower traces minus the torus lowering correction to −22836816/4376669 times form(iP(a), s₆r). Given these premises, the ordinary cubic trace equals −1412352/268943 times form(iP(a), s₆r) plus form(−K, a₋₁q), where a₋₁ denotes the mode of iP(a). Signed adjunction identifies this last term with form(a₅K, q).

## References

- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48WeightNinePrimaryTrace.casimir_mode_five_eq_zero_on_mixed_level`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48WeightNinePrimaryTrace.casimir_mode_five_eq_zero_on_vacuum_level`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48WeightNinePrimaryTrace.cubicTrace`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48WeightNinePrimaryTrace.cubicTrace_eq`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48WeightNinePrimaryTrace.cubicTrace_eq_of_trace_design`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48WeightNinePrimaryTrace.cubicTrace_eq_of_weightNine_decomposition`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48WeightNinePrimaryTrace.levelSixWord`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48WeightNinePrimaryTrace.lowerUnshifted`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48WeightNinePrimaryTrace.loweringCorrection`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48WeightNinePrimaryTrace.mixed_weightTwelve_trace_and_projection_zero`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48WeightNinePrimaryTrace.weightTwelve_derivative_defect`
- Dependency: [D5/S3/VertexAlgebra/StateField/C48CasimirSixthGram](C48CasimirSixthGram.md)
- Dependency: [D5/S3/VertexAlgebra/StateField/C48MixedWeightTwelveTrace](C48MixedWeightTwelveTrace.md)
- Narrative reference: [D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection](C48CasimirVacuumProjection.md)
