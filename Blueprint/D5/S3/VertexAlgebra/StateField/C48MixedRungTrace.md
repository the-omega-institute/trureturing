# Fourth trace of the c = 48 weight-four rung operator

## Abstract

Fourth trace of the c = 48 weight-four rung operator

**Theorem 1.1 (Fourth trace from the Ward contractions).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48MixedRungTrace.mixedRungOperator_fourth_trace`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48MixedRungTrace.mixedRungOperator_fourth_trace` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use the ordered tensor square of the weight-three primary space, with the tensor product of its symmetric nondegenerate pairing. The alternating contribution uses the wedge projection and the section sending a wedge to half the difference of the ordered tensors. Its exterior operator is (29/25)B*B + 2D*D − (3/8)I, where B is the bracket and D is the weight-five product. On the symmetric square the operator is (3/8)I + C*C + (75/2096) times coevaluation composed with evaluation.

Assume the two-point Ward contractions for B and D, a symmetric weight-four product C with CC* = 1593 I, and that C kills the coevaluation tensor. The trace of each normalized projector is the dimension of its channel by cyclicity. Evaluation of coevaluation gives the weight-three dimension. The remaining symmetric and alternating channels contribute their combined dimension times (3/8)⁴.

For primary dimensions 42,987,519, 40,448,921,875 and 8,463,511,703,277 at weights three, four and five, respectively, the fourth trace is 533775910978904951167998037281/65536.

**Theorem 1.2 (The operator of the pointwise mixed rung pairing).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48MixedRungTrace.mixedRungGram_fourth_trace`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48MixedRungTrace.mixedRungGram_fourth_trace` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The tensor pairing of an alternating section with an ordered tensor is half the determinant pairing. With the projected commutator factored through the exterior Ward operator, this normalization gives the commutator and half-bracket terms in the pointwise crossing formula. The primary product and inverse pairing give the remaining two Gram terms.

An endomorphism with these pairings on all ordered tensors therefore equals the Ward operator by nondegeneracy, and has the same fourth trace. The crossing identity for the actual modes is supplied by pointwise_mixed_rung_gram when its local conformal hypotheses hold.

## References

- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48MixedRungTrace.mixedRungGram_fourth_trace`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48MixedRungTrace.mixedRungOperator_fourth_trace`
- Dependency: [D5/S3/VertexAlgebra/StateField/C48MixedPrimarySpectrum](C48MixedPrimarySpectrum.md)
