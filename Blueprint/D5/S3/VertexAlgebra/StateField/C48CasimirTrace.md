# Signed Casimir pairings and conformal trace designs at central charge 48

## Abstract

Signed Casimir pairings and conformal trace designs at central charge 48

The Lean proofs come from the c=48 research checkpoint d4bd775d9401ff077706315ede318025a6cf04b7, C48CasimirTrace.lean. The trace and projection criterion follows Gerald Höhn, Conformal Designs based on Vertex Operator Algebras, §2 and Theorem 2.3 (arXiv math/0701626). The results below use the explicit grade-three splitting and mode adjoints.

For the pairing and vacuum results, work over ℂ with the c=48 Virasoro relations, the symmetric bilinear form and lower-grade hypotheses of C48LowerPairTrace, and zero grade one. The injective map i from P has image the grade-three primary summand, and its pullback of the form is the nondegenerate form s on P. The grade-three split identifies the remaining line with L₋₃ of the vacuum. Translation is L₋₁, the Virasoro adjoint sends L₋ᵣ to Lᵣ, and the adjoint of the jth mode of an embedded weight-three primary is minus its (4−j)th mode.

**Definition 1.1 (Ordinary Casimir).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirTrace.casimir`

*Formalization.* `D5/S3/VertexAlgebra/StateField/C48CasimirTrace.casimir` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For integer h, sum the (5−h)th mode of each embedded basis vector applied to its embedded s-dual basis vector, over a finite basis of P.

**Definition 1.2 (Weight-eight Casimir).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirTrace.casimirEight`

*Formalization.* `D5/S3/VertexAlgebra/StateField/C48CasimirTrace.casimirEight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The ordinary Casimir at h=8 uses mode −3.

**Definition 1.3 (Primary compression of a homogeneous zero mode).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirTrace.projectedZeroModeAt`

*Formalization.* `D5/S3/VertexAlgebra/StateField/C48CasimirTrace.projectedZeroModeAt` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Use a linear equivalence from P × ℂ to grade three to conjugate the grade-three block of the zero mode of a weight-h state. Include P as the first factor and read the first component of the output.

**Definition 1.4 (Weight-eight primary zero mode).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirTrace.projectedZeroMode`

*Formalization.* `D5/S3/VertexAlgebra/StateField/C48CasimirTrace.projectedZeroMode` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

At weight eight the primary compression uses ordinary mode 7.

**Definition 1.5 (Grade-three splitting for the primary embedding).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirTrace.splitOfRange`

*Formalization.* `D5/S3/VertexAlgebra/StateField/C48CasimirTrace.splitOfRange` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The grade-three linear equivalence sends (p, a) to the sum of the embedded primary i(p) and a times the vacuum descendant L₋₃ of the vacuum.

**Theorem 1.6 (Positive modes on embedded primaries).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirTrace.primary_highest`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48CasimirTrace.primary_highest` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the image of i is the embedded grade-three primary submodule, then Lᵣ annihilates i(p) for every p in P and every positive integer r.

**Theorem 1.7 (Signed Casimir pairing).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirTrace.casimir_pair_eq_signed_trace`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48CasimirTrace.casimir_pair_eq_signed_trace` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Pairing the ordinary Casimir of weight h with a homogeneous state v of weight h gives −(−1)^h times the trace of the primary compression of v's zero mode. The primary adjoint contributes the initial minus sign. Pairing skew symmetry against a dual primary kills the positive translation powers and gives the parity factor. Pairing the remaining mode against that dual primary extracts a diagonal entry.

**Theorem 1.8 (Even-weight Casimir pairing).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirTrace.casimir_pair_eq_neg_trace`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48CasimirTrace.casimir_pair_eq_neg_trace` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For even h the pairing is minus the primary zero-mode trace.

**Theorem 1.9 (Weight-eight Casimir pairing).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirTrace.casimirEight_pair_eq_neg_trace`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48CasimirTrace.casimirEight_pair_eq_neg_trace` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The weight-eight Casimir pairs with a weight-eight state as minus the trace of its primary zero-mode compression.

**Theorem 1.10 (Trace on the vacuum orthogonal complement).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirTrace.trace_eq_primary_of_vacuum_orthogonal`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48CasimirTrace.trace_eq_primary_of_vacuum_orthogonal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume h≥4, a finite-dimensional primary summand, translation L₋₁ and the Virasoro adjoint. If a weight-h state is orthogonal to the full weight-h vacuum level, adjunction makes both relevant Ward pairings vanish. The vacuum diagonal of its grade-three zero mode is zero, so the full trace equals the primary compression trace.

**Theorem 1.11 (Grade-three trace of a highest-weight insertion).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirTrace.trace_eq_primary_of_highest`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48CasimirTrace.trace_eq_primary_of_highest` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume h≥4, a finite-dimensional primary summand and translation L₋₁. If every strictly positive Virasoro mode kills the weight-h insertion, the two Ward terms vanish, so the full grade-three trace equals the primary compression trace.

**Theorem 1.12 (Weight-twelve primary one-point coefficient).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirTrace.casimirTwelve_pair_eq_neg_trace`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48CasimirTrace.casimirTwelve_pair_eq_neg_trace` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If a weight-twelve state is killed by every strictly positive Virasoro mode, the two Ward pairings vanish and its zero mode has zero vacuum diagonal. The weight-twelve Casimir pairs with that state as minus the full grade-three zero-mode trace at q in the c=48 one-point series.

**Theorem 1.13 (The embedded primary has grade three).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirTrace.primary_mem_grade_three`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48CasimirTrace.primary_mem_grade_three` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the image of the embedding is the primary summand mapped from grade three to the ambient algebra, every embedded primary lies in grade three.

**Theorem 1.14 (Homogeneity of the ordinary Casimir).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirTrace.casimir_mem_grade`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48CasimirTrace.casimir_mem_grade` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the image of i is the embedded grade-three primary submodule, then every summand in the ordinary Casimir lies in grade h by the homogeneous mode law, for every integer h.

**Definition 1.15 (Grade-three conformal trace design).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirTrace.GradeThreeConformalTraceDesign`

*Formalization.* `D5/S3/VertexAlgebra/StateField/C48CasimirTrace.GradeThreeConformalTraceDesign` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A linear projection preserves each grade, takes it into the corresponding Virasoro vacuum descendant level, fixes the vacuum, is idempotent and commutes with strictly positive Virasoro modes. The trace identity matches the full grade-three zero-mode traces of a homogeneous state and its projection for weights from zero through the design strength t.

**Theorem 1.16 (Vacuum membership from vanishing traces).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirTrace.casimir_mem_vacuum_of_trace_vanishing`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48CasimirTrace.casimir_mem_vacuum_of_trace_vanishing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume h≥4 and a finite-dimensional grade h with nondegenerate restricted form. If the full grade-three trace vanishes on every grade-h state orthogonal to all weight-h vacuum descendants, the ordinary Casimir belongs to their span. The two Ward pairings kill the vacuum diagonal on this orthogonal complement. The signed pairing then gives zero there, and the double orthogonal identifies the vacuum span.

**Theorem 1.17 (Vacuum membership under a trace design).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirTrace.casimir_mem_vacuum_of_trace_design`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48CasimirTrace.casimir_mem_vacuum_of_trace_design` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume 4≤h≤t and a finite-dimensional grade h with nondegenerate restricted form. A grade-three trace design of strength t puts the weight-h ordinary Casimir in the Virasoro vacuum descendant span. Commutation with positive modes shows by induction that the projection's kernel is orthogonal to the vacuum descendants. Nondegeneracy makes the projection zero on their orthogonal complement, so the design identity supplies the needed trace vanishing.

**Theorem 1.18 (Weight-eight vacuum membership).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirTrace.casimirEight_mem_vacuum`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48CasimirTrace.casimirEight_mem_vacuum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume finite-dimensional grade eight with nondegenerate restricted form. If the full grade-three trace vanishes on weight-eight states orthogonal to the weight-eight vacuum descendants, the weight-eight Casimir is in their span. A grade-three trace design of strength at least eight supplies that vanishing by the preceding argument.

## References

- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirTrace.GradeThreeConformalTraceDesign`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirTrace.casimir`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirTrace.casimirEight`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirTrace.casimirEight_mem_vacuum`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirTrace.casimirEight_pair_eq_neg_trace`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirTrace.casimirTwelve_pair_eq_neg_trace`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirTrace.casimir_mem_grade`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirTrace.casimir_mem_vacuum_of_trace_design`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirTrace.casimir_mem_vacuum_of_trace_vanishing`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirTrace.casimir_pair_eq_neg_trace`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirTrace.casimir_pair_eq_signed_trace`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirTrace.primary_highest`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirTrace.primary_mem_grade_three`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirTrace.projectedZeroMode`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirTrace.projectedZeroModeAt`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirTrace.splitOfRange`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirTrace.trace_eq_primary_of_highest`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirTrace.trace_eq_primary_of_vacuum_orthogonal`
- Dependency: [D5/S3/VertexAlgebra/StateField/C48PrimaryGradeThree](C48PrimaryGradeThree.md)
- Dependency: [D5/S3/VertexAlgebra/StateField/C48VacuumWordTrace](C48VacuumWordTrace.md)
- Dependency: [D5/S3/VertexAlgebra/StateField/SkewSymmetry](SkewSymmetry.md)
