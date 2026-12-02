# An alternating quartic factor of a domination polynomial

## Abstract

The domination polynomial of a connected graph on eight vertices has a monic irreducible quartic factor over the rationals whose root action has image A₄.

**Theorem 1.1 (Realization on eight vertices).**

$$\exists (G: \operatorname{SimpleGraph}\left(\operatorname{Fin}\left(8\right)\right)) (p: \mathbb{Q}[X]), \operatorname{Connected}\left(G\right) \land \operatorname{Monic}\left(p\right) \land \operatorname{natDegree}\left(p\right) = 4 \land \operatorname{Irreducible}\left(p\right) \land p \mid \operatorname{DomQ}\left(G\right) \land \operatorname{Injective}\left(\operatorname{GalAction}\left(p\right)\right) \land \operatorname{range}\left(\operatorname{GalAction}\left(p\right)\right) = \operatorname{AlternatingGroup}\left(\operatorname{Roots}\left(p\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Domination/AlternatingQuarticFactor.exists_connected_domination_quartic_alternating` (`✓ std3`). ∎

*Resolves.* `Problems/cosme-alvarez-zenteno-alternating-quartic-domination` (proved) by `D5/S3/Combinatorics/Graph/Domination/AlternatingQuarticFactor.exists_connected_domination_quartic_alternating`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"cosme-alvarez-zenteno-alternating-quartic-domination","declaration_gid":"D5/S3/Combinatorics/Graph/Domination/AlternatingQuarticFactor.exists_connected_domination_quartic_alternating","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* José Luis Cosme-Álvarez and Adrián Zenteno (2026). *On the inverse Galois problem for domination polynomials*. DOI: [10.48550/arXiv.2611.37797](https://doi.org/10.48550/arXiv.2611.37797). URL: <https://arxiv.org/abs/2611.37797v1>.

*Commentary.*

After Proposition 6.3, Cosme-Álvarez and Zenteno write, “Thus A₄ is the first even-order transitive group of degree at most four for which we do not know a realization by a domination polynomial.” In the statement, DomQ(G) is the integer domination polynomial with coefficients mapped to ℚ. Roots(p) is the set of roots in the splitting field of p, and GalAction(p) sends a splitting-field automorphism over ℚ to its permutation of those roots. The action is injective and its image is exactly the subgroup of even permutations.

Take the complete bipartite graph with parts {0, 1, 2, 3} and {4, 5, 6, 7}, and add edges 4–6 and 5–7. A dominating set either meets both parts, is the whole first part, or lies in the second part and hits both matched edges. Counting each class by subset size gives ((1 + X)⁴ − 1)² + X⁴ + ((1 + X)² − 1)². Over ℚ this is the product of X⁴ + 2X³ + 2X² and p = X⁴ + 6X³ + 14X² + 16X + 10.

The polynomial p(X − 2) = X⁴ − 2X³ + 2X² + 2 is Eisenstein at 2. The three complementary pairings of four roots yield the resolvent X³ − 14X² + 56X − 56, which is Eisenstein at 7 and splits in the quartic splitting field. The product of differences of the three resolvent roots equals the quartic Vandermonde determinant, whose square is 56². The square-Vandermonde parity lemma in LevensPascalian makes the quartic root action even. The transitive quartic root action and restriction to the resolvent splitting field make the group order divisible by 4 and 3, so its faithful image is the whole alternating group of order 12.

The realization concerns the irreducible quartic factor p in the sense of Proposition 6.3. The witness has a domination polynomial of degree eight, and the theorem gives the action on the four roots of p.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/AlternatingQuarticFactor.exists_connected_domination_quartic_alternating`
- Dependency: [D5/S3/Combinatorics/Graph/Domination/LeafSupportJoin](LeafSupportJoin.md)
- Dependency: [D5/S3/Factorization/Galois/LevensPascalian](../../../Factorization/Galois/LevensPascalian.md)
