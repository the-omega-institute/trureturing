# The pointwise weight-four rung pairing at central charge 48

## Abstract

The pointwise weight-four rung pairing at central charge 48

**Theorem 1.1 (Difference of the actual mode commutators).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48MixedRungGram.shifted_mode_commutator`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48MixedRungGram.shifted_mode_commutator` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For arbitrary states a and b of a bundled state-field vertex algebra, [a₃,b₁] − [a₂,b₂] = (a₁b)₃ + 2(a₂b)₂ + (a₃b)₁ as operators. The ordinary Borcherds sums have binomial rows (1,3,3,1) and (1,2,1). Their difference cancels the zeroth iterate.

Use the local c = 48 OPE for four embedded weight-three primaries a, b, c and d. Let B(a,b) denote the alternating primary product and C(a,b) the weight-four primary product. The forms s and s₄ restrict the invariant symmetric form to the respective primary channels. The argument uses the normalized conformal line in grade two, the Virasoro commutator and adjoints, translation by L₋₁, positive-mode annihilation on the primary inputs and the odd primary adjoint.

**Theorem 1.2 (Gram crossing with the full mode commutator).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48MixedRungGram.pointwise_mixed_rung_gram_raw`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48MixedRungGram.pointwise_mixed_rung_gram_raw` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The pairing of a₁c with b₁d is −form(c,[a₂,b₂]d) + s₄(C(a,b),C(c,d)) + ½s(B(a,b),B(c,d)) + (75/2096)s(a,b)s(c,d) + (3/8)s(a,d)s(b,c). The odd primary adjoint moves a₁ to −a₃. Skew symmetry inside the pairing and the local OPE give the weight-four and alternating channels. The three Virasoro vacuum zero modes act on weight-three primaries by 9, 15 and −6, respectively. The grade-two line and the adjoint give a₃b = −s(a,b)ω/8. Commuting a₃ past b₁ produces the last term since b₁ω = 3b.

**Theorem 1.3 (Gram crossing with the projected primary action).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48MixedRungGram.pointwise_mixed_rung_gram`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48MixedRungGram.pointwise_mixed_rung_gram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write Aₐ for a₂ projected to the weight-three primaries. The paired raw commutator differs from s(c,[Aₐ,Aᵦ]d) by −(3/8)s(b,d)s(c,a) + (3/8)s(a,d)s(c,b). This follows from the vacuum component of each inner iterate and a₂(L₋₃𝟙) = 6a. In the Gram formula, the surviving crossed term with the projected commutator is (3/8)s(a,c)s(b,d).

## References

- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48MixedRungGram.pointwise_mixed_rung_gram`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48MixedRungGram.pointwise_mixed_rung_gram_raw`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48MixedRungGram.shifted_mode_commutator`
- Dependency: [D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection](C48CasimirVacuumProjection.md)
- Dependency: [D5/S3/VertexAlgebra/StateField/C48MixedPrimaryOPE](C48MixedPrimaryOPE.md)
