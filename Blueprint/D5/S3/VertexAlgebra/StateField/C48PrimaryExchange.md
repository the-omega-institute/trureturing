# Weight-twelve primary exchange and weight-fourteen trace vanishing at central charge 48

## Abstract

Weight-twelve primary exchange and weight-fourteen trace vanishing at central charge 48

Let P₁₂ be the grade-twelve subspace killed by all positive Virasoro modes. Write Tₙ(v) for the trace of mode 11 of v on grade n, given by the usual matrix trace on finite-dimensional grades. Take a finite basis (uᵢ) of P₁₂ and its dual (uⁱ) for the nondegenerate restriction B of the complex bilinear form.

Assume the central-charge-48 graded state-field and adjoint hypotheses of the Casimir calculation, with grade one zero, the isometric embedding of the 42,987,519-dimensional grade-three primary space, and finite-dimensional grades four through eleven with nondegenerate restricted form. Assume grade three is a conformal 11-design. The residual K of the weight-twelve Casimir after vacuum projection is then primary and has known bilinear square. See `D5/S3/VertexAlgebra/StateField/C48CasimirSixthGram`.

**Theorem 1.1 (The grade-three dual-basis contraction).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48PrimaryExchange.gradeThree_primary_exchange`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48PrimaryExchange.gradeThree_primary_exchange` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Positive Virasoro modes kill v in P₁₂, so Virasoro adjointness makes v orthogonal to the weight-twelve vacuum descendants. The trace defect with zero vacuum representative gives T₃(v) = −B(K,v). In the sum of T₃(uᵢ)T₃(uⁱ) the two minus signs cancel. The dual-basis expansion K = ∑ᵢ B(K,uᵢ)uⁱ turns that sum into B(K,K) = 46764556031250 / 230351.

**Theorem 1.2 (The rank-one exchange across all grades).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48PrimaryExchange.primary_exchange`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48PrimaryExchange.primary_exchange` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In addition, assume that for each v in P₁₂ there is a weight-36 modular form on SL₂(ℤ) with q-expansion (Δ(q)/q)² times the ordinary trace series ∑ₙ Tₙ(v)qⁿ. The traces in grades zero, one and two vanish by creativity on the vacuum, vanishing of grade one, and skew symmetry with the conformal state and the positive-mode conditions, respectively. Write the ordinary trace series as q²S. Two divisions of the weight-36 form by Δ yield a weight-twelve cusp form with q-expansion S. Its coefficient at q determines the scalar multiple of Δ, so the ordinary trace series is T₃(v) times q²Δ(q). For every m and n the sum of Tₘ(uᵢ)Tₙ(uⁱ) is therefore 46764556031250 / 230351 times the product of coefficients m and n of q²Δ(q). This outer product has rank one since the scalar is nonzero and the coefficient of q³ in q²Δ(q) is 1.

**Theorem 1.3 (Vanishing of the ordinary weight-fourteen trace series).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48PrimaryExchange.primary_ordinary_trace_series_fourteen_zero`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48PrimaryExchange.primary_ordinary_trace_series_fourteen_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a weight-fourteen primary v let T be the ordinary trace series whose grade-n coefficient is the trace of mode 13 of v on grade n. Grade zero is spanned by the vacuum, grade one is zero, and grade two is spanned by the conformal state. The same low-grade calculation gives T = q²S with S of order at least one. If (Δ(q)/q)²T is the expansion of a weight-38 level-one modular form, two divisions by Δ give a weight-fourteen form with expansion S. The third division gives a weight-two form, which vanishes at level one, so T is zero.

**Theorem 1.4 (Vanishing from a holomorphic shifted trace).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48PrimaryExchange.primary_ordinary_trace_series_fourteen_zero_of_shifted`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48PrimaryExchange.primary_ordinary_trace_series_fourteen_zero_of_shifted` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the same lower-grade and primary hypotheses, it suffices that S, whose coefficient at qⁿ is the ordinary trace in grade n + 2, is the expansion of a holomorphic weight-fourteen level-one form. One division by Δ gives zero by the weight-two vanishing theorem, and T = q²S gives the ordinary trace series.

**Theorem 1.5 (Vanishing of the compressed grade-three trace).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48PrimaryExchange.projected_zeroModeTrace_fourteen_zero`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48PrimaryExchange.projected_zeroModeTrace_fourteen_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With the grade-three splitting into the finite-dimensional embedded primary space and the vacuum descendant line, and with translation given by L₋₁, the positive-mode conditions give zero vacuum diagonal. The trace of the compression of mode 13 to the primary space equals the full grade-three trace, the coefficient of T in degree three, which vanishes under the same regularized modularity hypothesis.

The discriminant divisions, ordinary-series shift and weight-fourteen vanishing are adapted from lexa-ms, C48PrimaryTraceModularity.lean at research commit 9be1f20a2191e6dec80c018c81077d625a4941fa. The low-grade vanishing argument follows the skew-symmetry and creativity calculation in lexa-ms, C48Character.lean at ca0f3ae35325c884f10e242a415b3764325fd881.

## References

- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48PrimaryExchange.gradeThree_primary_exchange`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48PrimaryExchange.primary_exchange`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48PrimaryExchange.primary_ordinary_trace_series_fourteen_zero`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48PrimaryExchange.primary_ordinary_trace_series_fourteen_zero_of_shifted`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48PrimaryExchange.projected_zeroModeTrace_fourteen_zero`
- Dependency: [D5/S3/VertexAlgebra/StateField/C48CasimirSixthGram](C48CasimirSixthGram.md)
- Narrative reference: [D5/S3/VertexAlgebra/StateField/C48CasimirSixthGram](C48CasimirSixthGram.md)
