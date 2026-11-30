# Scalarity of the Casimir self-commutator at every offset

## Abstract

Scalarity of the Casimir self-commutator at every offset

Work over ℂ with a graded state-field vertex algebra and the primary spaces Pₙ for ω. Fix K in P₁₂, the inclusion i₃ of P₃ into grade three, and a linear map π₃ from grade three into P₃. Use ordinary mode indices K₍ⱼ₎.

**Definition 1.1 (The actual signed-offset commutator).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirCommutatorScalarity.compressedCommutatorAt`

*Formalization.* `D5/S3/VertexAlgebra/StateField/C48CasimirCommutatorScalarity.compressedCommutatorAt` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For any integer t, put Q(t) = π₃[K₍₁₁₊ₜ₎, K₍₁₁₋ₜ₎]i₃. The first product factors through grade 3+t and the second through grade 3−t.

**Theorem 1.2 (Agreement at the first six offsets).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirCommutatorScalarity.compressedCommutatorAt_fin`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48CasimirCommutatorScalarity.compressedCommutatorAt_fin` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At t = x+1 for x in Fin 6, Q(t) is the compressed commutator of the weight-nine Gram theorem.

**Definition 1.3 (Compressed zero modes of the self-OPE).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirCommutatorScalarity.compressedSelfOPEZeroMode`

*Formalization.* `D5/S3/VertexAlgebra/StateField/C48CasimirCommutatorScalarity.compressedSelfOPEZeroMode` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For j ≥ 0, put Zⱼ equal to the ordinary zero mode of the state K₍ⱼ₎K of weight 23−j, compressed via i₃ and π₃.

**Theorem 1.4 (Six scalar samples force all-offset scalarity).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirCommutatorScalarity.compressedCommutatorAt_scalar`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48CasimirCommutatorScalarity.compressedCommutatorAt_scalar` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume Zⱼ is scalar for 12 ≤ j < 24, and assume the weight-nine compressed commutators are scalar at offsets one through six. Then Q(t) is scalar for every integer t.

The finite ordinary Borcherds identity expands Q(t) as the sum of binomial(11+t,j) Zⱼ for 0 ≤ j < 24. The terms with j ≥ 12 vanish in the quotient by scalar identities. In each basis coordinate of the quotient, the remaining binomial terms are polynomials of degree at most eleven by the falling factorial formula.

Swapping t and −t negates the actual commutator. Antisymmetrizing the coordinate polynomial as (p(t)−p(−t))/2 keeps the same coordinate values on the integers and leaves only odd powers. The result is tR(t²) with R of degree at most five. The six scalar samples give R(1) = R(4) = R(9) = R(16) = R(25) = R(36) = 0. The Vandermonde identity forces every coefficient to vanish, so every coordinate of the quotient commutator is zero.

**Theorem 1.5 (All-offset scalarity from the weight-nine Ward data and Gram).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CasimirCommutatorScalarity.compressedCommutatorAt_scalar_of_ward`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48CasimirCommutatorScalarity.compressedCommutatorAt_scalar_of_ward` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Supply the weight-nine commutator Ward readouts and the corresponding projected Casimir Gram. The low readouts give scalarity at offsets one through five. The sixth readout is a scalar identity plus the compressed Gram, which is itself scalar. Together with scalarity of Zⱼ for 12 ≤ j < 24, these give scalarity of Q(t) at every integer offset.

## References

- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirCommutatorScalarity.compressedCommutatorAt`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirCommutatorScalarity.compressedCommutatorAt_fin`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirCommutatorScalarity.compressedCommutatorAt_scalar`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirCommutatorScalarity.compressedCommutatorAt_scalar_of_ward`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CasimirCommutatorScalarity.compressedSelfOPEZeroMode`
- Dependency: [D5/S3/VertexAlgebra/StateField/C48WeightNineCommutatorGram](C48WeightNineCommutatorGram.md)
