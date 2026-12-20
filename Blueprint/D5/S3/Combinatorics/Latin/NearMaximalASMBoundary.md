# Near-maximal edge fibers for alternating sign arrays

## Abstract

Corner deletion gives equal four-statistic counts on the two near-maximal edge slices.

Fischer Section 8 records Behrend's four-statistic conjecture. For matrices the boundaries are the greatest all-zero upper corner sizes, as in Gangl Section 1. For triangles they count consecutive all-zero columns from each end. An exact zero margin forces a nonzero in the corresponding extreme column, which locates the unique top-row one. This uses signed alternation and unit row sums.

**Theorem 1.1 (Matrix corner deletion).**

$$\forall n \in \mathrm{Nat},\; \forall right \in \mathrm{Bool},\; \forall A \in \operatorname{Grid}\left(n + 1, n + 1\right),\; (\operatorname{IsASM}\left(A\right)) \Rightarrow ((\operatorname{ExactSize}\left(\operatorname{ASMEdge}\left(right, A\right), 0\right)) \Rightarrow ((\operatorname{IsASM}\left(\operatorname{deleteASMCorner}\left(right, A\right)\right)) \land ((\operatorname{minusOnes}\left(\operatorname{deleteASMCorner}\left(right, A\right)\right) = \operatorname{minusOnes}\left(A\right)) \land (\operatorname{inversion}\left(\operatorname{deleteASMCorner}\left(right, A\right)\right) = \operatorname{inversion}\left(A\right) - \operatorname{shift}\left(right, n\right)))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Latin/NearMaximalASMBoundary.asm_delete_corner` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ilse Fischer (2018). *Enumeration of alternating sign triangles using a constant term approach*. DOI: [10.48550/arXiv.1804.03630](https://doi.org/10.48550/arXiv.1804.03630). URL: <https://arxiv.org/abs/1804.03630v1>.

*Acknowledgement.* Arvind Ayyer, Roger E. Behrend, Ilse Fischer (2020). *Extreme diagonally and antidiagonally symmetric alternating sign matrices of odd order*. DOI: [10.48550/arXiv.1611.03823](https://doi.org/10.48550/arXiv.1611.03823). URL: <https://arxiv.org/abs/1611.03823v2>.

*Acknowledgement.* Moritz Gangl (2026). *Alternating sign matrices and alternating sign triangles with prescribed zero boundaries*. DOI: [10.48550/arXiv.2612.28892](https://doi.org/10.48550/arXiv.2612.28892). URL: <https://arxiv.org/abs/2612.28892v1>.

*Commentary.*

The side parameter selects the right edge when true and the left edge when false. ASMEdge selects ASMRight or ASMLeft. Deletion removes the first row and the selected extreme column. The deleted column is zero below its top entry. The remaining rows have signed entries, alternating nonzero entries and sum one. Every retained column keeps its sum and alternation. The minus-one count is unchanged. In the inversion sum the removed one contributes zero on the left and n on the right, since each of the n lower rows contributes its full signed sum on the right.

**Theorem 1.2 (Triangle corner deletion).**

$$\forall n \in \mathrm{Nat},\; \forall right \in \mathrm{Bool},\; (1 \le n) \Rightarrow (\forall T \in \operatorname{Grid}\left(n + 1, \operatorname{width}\left(n + 1\right)\right),\; (\operatorname{IsAST}\left(T\right)) \Rightarrow ((\operatorname{ExactSize}\left(\operatorname{ASTEdge}\left(right, T\right), 0\right)) \Rightarrow ((\operatorname{IsAST}\left(\operatorname{deleteASTCorner}\left(T\right)\right)) \land ((\operatorname{triangleMinusOnes}\left(\operatorname{deleteASTCorner}\left(T\right)\right) = \operatorname{triangleMinusOnes}\left(T\right)) \land (\operatorname{triangleInversion}\left(\operatorname{deleteASTCorner}\left(T\right)\right) = \operatorname{triangleInversion}\left(T\right) - \operatorname{shift}\left(right, n\right))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Latin/NearMaximalASMBoundary.ast_delete_corner` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ilse Fischer (2018). *Enumeration of alternating sign triangles using a constant term approach*. DOI: [10.48550/arXiv.1804.03630](https://doi.org/10.48550/arXiv.1804.03630). URL: <https://arxiv.org/abs/1804.03630v1>.

*Acknowledgement.* Arvind Ayyer, Roger E. Behrend, Ilse Fischer (2020). *Extreme diagonally and antidiagonally symmetric alternating sign matrices of odd order*. DOI: [10.48550/arXiv.1611.03823](https://doi.org/10.48550/arXiv.1611.03823). URL: <https://arxiv.org/abs/1611.03823v2>.

*Acknowledgement.* Moritz Gangl (2026). *Alternating sign matrices and alternating sign triangles with prescribed zero boundaries*. DOI: [10.48550/arXiv.2612.28892](https://doi.org/10.48550/arXiv.2612.28892). URL: <https://arxiv.org/abs/2612.28892v1>.

*Commentary.*

ASTEdge selects ASTRight or ASTLeft by the same convention. In zero-based coordinates the order n triangle retains the entries at row i plus one and column j plus one of the order n plus one triangle. The two outer columns are zero below the first row. Deletion preserves signed alternation, unit row sums, triangular support and the topmost-nonzero column condition. The triangle weight sums agree with those on the zero-padded rectangle. The minus-one count stays fixed and inversion decreases by shift, which is n on the right and zero on the left.

**Theorem 1.3 (Equality of the two exact edge fiber counts).**

$$\forall n \in \mathrm{Nat},\; \forall l \in \mathrm{Nat},\; \forall r \in \mathrm{Nat},\; (2 \le n) \Rightarrow ((((l = 0) \land (r = n - 2)) \lor ((l = n - 2) \land (r = 0))) \Rightarrow (\forall m \in \mathbb{Z},\; \forall k \in \mathbb{Z},\; \operatorname{NatCard}\left(\operatorname{ASTFiber}\left(n, l, r, m, k\right)\right) = \operatorname{NatCard}\left(\operatorname{ASMFiber}\left(n, l, r, m, k\right)\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Latin/NearMaximalASMBoundary.nearBoundary_counts` (`✓ std3`). ∎

*Resolves.* `Problems/behrend-fischer-2018-near-maximal-edge-four-statistic-asm-ast` (proved) by `D5/S3/Combinatorics/Latin/NearMaximalASMBoundary.nearBoundary_counts`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"behrend-fischer-2018-near-maximal-edge-four-statistic-asm-ast","declaration_gid":"D5/S3/Combinatorics/Latin/NearMaximalASMBoundary.nearBoundary_counts","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Ilse Fischer (2018). *Enumeration of alternating sign triangles using a constant term approach*. DOI: [10.48550/arXiv.1804.03630](https://doi.org/10.48550/arXiv.1804.03630). URL: <https://arxiv.org/abs/1804.03630v1>.

*Acknowledgement.* Arvind Ayyer, Roger E. Behrend, Ilse Fischer (2020). *Extreme diagonally and antidiagonally symmetric alternating sign matrices of odd order*. DOI: [10.48550/arXiv.1611.03823](https://doi.org/10.48550/arXiv.1611.03823). URL: <https://arxiv.org/abs/1611.03823v2>.

*Acknowledgement.* Moritz Gangl (2026). *Alternating sign matrices and alternating sign triangles with prescribed zero boundaries*. DOI: [10.48550/arXiv.2612.28892](https://doi.org/10.48550/arXiv.2612.28892). URL: <https://arxiv.org/abs/2612.28892v1>.

*Commentary.*

For ASM and AST the order-two zero-zero fibers are empty because both extreme top entries would have to equal one. For order n at least three, deletion reduces the opposite margin from n minus two to n minus three. The margin on the deletion side is now zero or one. Insertion reverses deletion in each family, so the smaller weighted fiber splits into the smaller near-maximal slice and a maximal slice with sum equal to its order minus one. The maximalBoundaryFiberEquiv identifies the maximal summands. Induction identifies the near-maximal summands at the same shifted integer inversion value. This gives equal finite cardinalities for each exact pair of edges and both integer weights.

## References

- Truth anchor: `D5/S3/Combinatorics/Latin/NearMaximalASMBoundary.asm_delete_corner`
- Truth anchor: `D5/S3/Combinatorics/Latin/NearMaximalASMBoundary.ast_delete_corner`
- Truth anchor: `D5/S3/Combinatorics/Latin/NearMaximalASMBoundary.nearBoundary_counts`
- Dependency: [D5/S3/Combinatorics/Latin/MaximalASMBoundary](MaximalASMBoundary.md)
