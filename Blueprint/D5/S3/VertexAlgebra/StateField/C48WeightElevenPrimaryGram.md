# The conditional polarized weight-eleven Casimir Gram

## Abstract

The conditional polarized weight-eleven Casimir Gram

Work with a graded complex state-field vertex algebra, its central-charge-48 Virasoro relations, and a symmetric ambient bilinear form B. Let K be a weight-twelve primary and Pₙ the full weight-n primary space. Use the ordinary mode convention Kⱼ with grade shift 11−j and the pairing-preserving primary projections π₃, π₉ and π₁₁.

**Definition 1.1 (The eighth compressed commutator).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48WeightElevenPrimaryGram.compressedEighth`

*Formalization.* `D5/S3/VertexAlgebra/StateField/C48WeightElevenPrimaryGram.compressedEighth` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The exact block expression is π₃ composed with the difference G.modeProduct hK hK 3 11 − G.modeProduct hK hK 3 (−5), composed with the inclusion of P₃ into grade three. Here hK is the grade-twelve membership of K. This is the offset-eight readout in the ordinary commutator convention with the term through grade 11 first.

**Definition 1.2 (The projected third mode).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48WeightElevenPrimaryGram.projectedCasimirThree`

*Formalization.* `D5/S3/VertexAlgebra/StateField/C48WeightElevenPrimaryGram.projectedCasimirThree` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Define T from P₃ into P₁₁ by applying K₃ and then π₁₁. The intermediate state belongs to grade eleven.

**Theorem 1.3 (The raw bilinear Gram).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48WeightElevenPrimaryGram.raw_gram_of_eighth`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48WeightElevenPrimaryGram.raw_gram_of_eighth` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

K₁₉ lowers a grade-three input to grade −5, whose space is zero. Under the even-primary adjunction B(K₁₉x,y) = B(x,K₃y), and the grade-three pairing identity, the compressed eighth commutator paired against b gives B(K₃a,K₃b).

**Theorem 1.4 (Common level-eight descendant Gram).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48WeightElevenPrimaryGram.level_eight_descendant_gram`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48WeightElevenPrimaryGram.level_eight_descendant_gram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finite family of positive-index words of total level eight and arbitrary common complex coefficients, the same linear combination D of the actual creation words acts on each primary input. Positive-mode adjunction and the Virasoro recurrence at central charge 48 and highest weight three reduce each ordered word-pair Gram to an integer times B(a,b). Summing with the two coefficient factors yields B(Da,Db) = t B(a,b) for a common scalar t.

**Theorem 1.5 (The polarized primary Gram and its image).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48WeightElevenPrimaryGram.projectedCasimirThree_gram`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48WeightElevenPrimaryGram.projectedCasimirThree_gram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume the eighth compressed commutator is scalar s and the projected fifth mode F₉ = π₉ K₅ has Gram (378384515625/1075772)B. The actual level-two descendant subtraction U from weight nine gives B(K₃a−Ua,K₃b−Ub) = B(K₃a,K₃b) − (60420/353) B(F₉a,F₉b). Supply the decomposition K₃a−Ua = Da+qa with D the common level-eight creation combination and qa in P₁₁. The decomposition is a hypothesis on the actual modes, including the absence of further contributions such as weight-ten descendants and the existence of input-independent coefficients for the weight-three family. Positive Virasoro modes kill P₁₁, so adjunction kills its cross pairings with both descendant families. Pairing preservation by π₁₁ identifies the Gram of T with the Gram of q. Subtracting the remaining descendant Gram gives B(Ta,Tb) = (s−(60420/353)(378384515625/1075772)−t) B(a,b).

Assume B restricted to P₃ is nondegenerate and a finite basis with 42,987,519 vectors is given. Assume the analytic trace readout, the sum of B(Tbᵢ,Tbⁱ) over this basis and its B-dual, is 52050596975153550000/95663. Each input basis/dual pair has pairing one, so division by the dimension gives B(Ta,Tb) = (1210830450000/95663) B(a,b). The coefficient is nonzero, yielding injectivity of T and a nondegenerate restriction of B to its image.

## References

- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48WeightElevenPrimaryGram.compressedEighth`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48WeightElevenPrimaryGram.level_eight_descendant_gram`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48WeightElevenPrimaryGram.projectedCasimirThree`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48WeightElevenPrimaryGram.projectedCasimirThree_gram`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48WeightElevenPrimaryGram.raw_gram_of_eighth`
- Dependency: [D5/S3/VertexAlgebra/StateField/C48WeightElevenDescendant](C48WeightElevenDescendant.md)
- Dependency: [D5/S3/VertexAlgebra/StateField/C48WeightNineCommutatorGram](C48WeightNineCommutatorGram.md)
