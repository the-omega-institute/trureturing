# The weight-nine descendant subtraction at weight eleven

## Abstract

The weight-nine descendant subtraction at weight eleven

Let Pₙ be the full weight-n Virasoro primary space of a graded complex state-field vertex algebra, consisting of grade-n vectors of L₀ eigenvalue n killed by every positive Virasoro mode. Write B for its ambient bilinear pairing and also for its restriction to P₉. Use the central-charge-48 Virasoro relations and the adjunction B(L₋ᵣx,y) = B(x,Lᵣy). Let K belong to P₁₂, let a and b belong to P₃, and write Kⱼ for the actual j-th mode of K.

**Definition 1.1 (The two descendant families).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48WeightElevenDescendant.levelTwo`

*Formalization.* `D5/S3/VertexAlgebra/StateField/C48WeightElevenDescendant.levelTwo` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The subspace is the range of (p,q) ↦ L₋₂p + L₋₁²q for p and q in P₉. The two positive partitions of two produce these two words.

**Definition 1.2 (The projected fifth mode).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48WeightElevenDescendant.projectedModeFive`

*Formalization.* `D5/S3/VertexAlgebra/StateField/C48WeightElevenDescendant.projectedModeFive` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a complex linear map π₉ from grade nine to P₉, define F(a) = π₉(K₅a). The grading puts K₅a in grade nine.

**Definition 1.3 (The descendant component).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48WeightElevenDescendant.descendantProjection`

*Formalization.* `D5/S3/VertexAlgebra/StateField/C48WeightElevenDescendant.descendantProjection` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Set U(a) = (19/353)L₋₂F(a) + (175/353)L₋₁²F(a).

**Theorem 1.4 (The two local Ward equations).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48WeightElevenDescendant.weight_eleven_ward`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48WeightElevenDescendant.weight_eleven_ward` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume the state-field translation is L₋₁. Commuting L₂ past K₃ gives 30K₅ on a. Commuting L₁ twice, first past K₃ and then K₄, gives 19·18 K₅. Thus L₂K₃a = 30K₅a and L₁²K₃a = 342K₅a.

**Theorem 1.5 (The level-two bilinear Gram matrix).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48WeightElevenDescendant.level_two_gram`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48WeightElevenDescendant.level_two_gram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each p and q in P₉, pair the ordered words L₋₂ and L₋₁² acting on p and q. Their Gram matrix has rows (60,54) and (54,684), each multiplied by B(p,q). Virasoro commutation gives 4·9 + 24 in the first diagonal entry, 3·18 in the mixed entries, and 38·18 in the second diagonal entry.

**Theorem 1.6 (Orthogonality to the descendant span).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48WeightElevenDescendant.weight_eleven_projection`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48WeightElevenDescendant.weight_eleven_projection` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume translation is L₋₁ and π₉ preserves B(π₉v,p) = B(v,p) for every v in grade nine and p in P₉. The two Gram rows applied to the coefficients of U(a) recover the Ward factors 30 and 342. Thus U(a) belongs to the descendant span, and B(K₃a − U(a),w) = 0 for every w in that span.

**Theorem 1.7 (The polarized descendant contribution).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48WeightElevenDescendant.descendant_projection_pair`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48WeightElevenDescendant.descendant_projection_pair` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The Gram matrix gives B(U(a),U(b)) = (60420/353) B(F(a),F(b)). The same coefficient multiplies the weight-nine primary contribution in any finite bilinear contraction of these pairings.

**Theorem 1.8 (Subtraction in the symmetric pairing).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48WeightElevenDescendant.weight_eleven_primary_subtraction`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48WeightElevenDescendant.weight_eleven_primary_subtraction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the projection and translation hypotheses, symmetry of B gives B(w,K₃a − U(a)) = 0 for every w in the descendant span. Expanding the two residuals yields B(K₃a − U(a),K₃b − U(b)) = B(K₃a,K₃b) − (60420/353) B(F(a),F(b)).

**Theorem 1.9 (Uniqueness of the component).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48WeightElevenDescendant.descendant_projection_unique`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48WeightElevenDescendant.descendant_projection_unique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the projection and translation hypotheses, assume B restricts nondegenerately to P₉. The Gram matrix has determinant 38124. Testing the difference of two candidates against the two families forces both primary coordinates to vanish. Thus U(a) is the unique vector v in the descendant span satisfying B(K₃a − v,w) = 0 for every w in the span.

## References

- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48WeightElevenDescendant.descendantProjection`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48WeightElevenDescendant.descendant_projection_pair`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48WeightElevenDescendant.descendant_projection_unique`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48WeightElevenDescendant.levelTwo`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48WeightElevenDescendant.level_two_gram`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48WeightElevenDescendant.projectedModeFive`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48WeightElevenDescendant.weight_eleven_primary_subtraction`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48WeightElevenDescendant.weight_eleven_projection`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48WeightElevenDescendant.weight_eleven_ward`
- Dependency: [D5/S3/VertexAlgebra/StateField/C48WeightNinePrimaryRank](C48WeightNinePrimaryRank.md)
