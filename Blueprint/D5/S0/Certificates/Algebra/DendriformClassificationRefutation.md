# Rikhsiboev Problem 7.3 and the published dendriform lists

## Abstract

The two printed small-characteristic dendriform lists fail correctness.

**Definition 1.1 (Completeness and validity obligations).**

$$(\exists (F: \operatorname{Type} 0) [\operatorname{Field}\left(F\right)], \operatorname{CharP}\left(F, 2\right) \land \text{the\ table\ over\ F\ is\ complete}) \lor (\exists (F: \operatorname{Type} 0) [\operatorname{Field}\left(F\right)], \operatorname{CharP}\left(F, 3\right) \land \text{the\ table\ over\ F\ is\ valid})$$

*Formalization.* `D5/S0/Certificates/Algebra/DendriformClassificationRefutation.claim` (`✓ std3`).

*Citation.* I. S. Rakhimov and U. Bekbaev (2025). *Two-dimensional Dendriform Algebra Structures over Any Base Field*. DOI: [10.47836/mjms.19.3.07](https://doi.org/10.47836/mjms.19.3.07). URL: <https://mjms.upm.edu.my/fullpaper/2025-September-19-3/Rakhimov%2C%20I.%20S.-891-920.pdf>.

*Commentary.*

Let V be the coordinate plane F × F of a field F. A pair (P, Q) consists of two F-bilinear maps from V × V to V. For c = 2 or 3, each allowed label of the corresponding theorem gives two matrices A and B, in that order. For x = (a,b) and y = (d,e), the products P(x,y) and Q(x,y) multiply A and B, respectively, by the column (ad, ae, bd, be).

Dend (P, Q) requires, for all x, y, z in V, the three identities P(P(x,y),z) = P(x,P(y,z)) + P(x,Q(y,z)), P(Q(x,y),z) = Q(x,P(y,z)), and Q(P(x,y),z) + Q(Q(x,y),z) = Q(x,Q(y,z)). An isomorphism to (P′, Q′) is an invertible F-linear map f with f(P(x,y)) = P′(f(x),f(y)) and f(Q(x,y)) = Q′(f(x),f(y)) for all x, y.

Completeness says that every pair of nonzero F-bilinear maps (P, Q) satisfying Dend is isomorphic to an allowed entry of Theorem 3.3 on pp. 916–917. Validity says that the products of every allowed entry of Theorem 3.4 on pp. 917–918 satisfy Dend. The two assertions come from completeness and validity, respectively, of the printed classifications.

Each table has labels 1–15 in journal order. For characteristic 2, the allowed parameters are δ₁ ≠ 0 at label 1, γ₄ ≠ 0 at label 2, and δ₄ ∈ {0,1} at label 10. For characteristic 3, they are δ₁ ≠ 0 at label 1 and δ₄ ∈ {0,1} at label 5. All parameters are elements of F and the other labels have no parameters.

**Theorem 1.2 (The two obligations both fail).**

$$\neg ((\exists (F: \operatorname{Type} 0) [\operatorname{Field}\left(F\right)], \operatorname{CharP}\left(F, 2\right) \land \text{the\ table\ over\ F\ is\ complete}) \lor (\exists (F: \operatorname{Type} 0) [\operatorname{Field}\left(F\right)], \operatorname{CharP}\left(F, 3\right) \land \text{the\ table\ over\ F\ is\ valid}))$$

*Proof.* Machine-checked in Lean as `D5/S0/Certificates/Algebra/DendriformClassificationRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/rikhsiboev-2026-problem-7-3-dendriform-classification` (refuted) by `D5/S0/Certificates/Algebra/DendriformClassificationRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"rikhsiboev-2026-problem-7-3-dendriform-classification","declaration_gid":"D5/S0/Certificates/Algebra/DendriformClassificationRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Ikrom M. Rikhsiboev (2026). *Classification problems for diassociative and dendriform algebras: a survey*. DOI: [10.48550/arxiv.2611.19249](https://doi.org/10.48550/arxiv.2611.19249). URL: <https://arxiv.org/abs/2611.19249v2>.

*Commentary.*

In every field of characteristic 2 take P((a,b),(d,e)) = (ad, ad − ae + be) and Q((a,b),(d,e)) = (0, −ad + ae). Expansion gives all three identities. P(e₂,e₂) and Q(e₁,e₂) both equal e₂. If P((a,b),(a,b)) = 0, its first coordinate forces a = 0, and then the second forces b = 0. Here e₁ = (1,0) and e₂ = (0,1).

The left-product matrix of label 2 has zero first column. Each other left-product matrix has zero fourth column. The corresponding basis vector has left square zero, and its nonzero inverse image under any isomorphism would have left square zero in the model. Thus the table is incomplete over every field of characteristic 2.

In every field of characteristic 3 take label 5 at δ₄ = 1. Its A has rows (0,0,0,0), (0,2,1,0) and its B has rows (1,0,0,0), (0,1,0,1). At (e₁,e₂,e₂), the first identity has sides 0 and 2e₂. Thus the table contains an invalid entry over every field of characteristic 3. The public certificate uses Type 0. Both private proofs work in any carrier universe. Corrected exhaustive classifications, including isomorphism and parameter identifications, remain open.

## References

- Truth anchor: `D5/S0/Certificates/Algebra/DendriformClassificationRefutation.claim`
- Truth anchor: `D5/S0/Certificates/Algebra/DendriformClassificationRefutation.result`
