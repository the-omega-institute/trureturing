# The maximal-boundary four-statistic identity

## Abstract

Gangl's crop-and-rotate bijection preserves both weights on the maximal-boundary slice of Behrend's conjecture.

Fischer Section 8 records Behrend's conjecture for the joint distribution of maximal left and right zero boundaries, the number of minus ones and inversion. Here the order n is positive and the prescribed sizes l and r sum to n minus one. Gangl Lemma 2.1 supplies the crop-and-rotate bijection and preservation of the number of minus ones. The additional result is inversion preservation and the resulting equality of exact joint fibers.

**Theorem 1.1 (Triangular support in source indices).**

$$\forall n \in \mathrm{Nat},\; \forall i \in \operatorname{Fin}\left(n\right),\; \forall j \in \operatorname{Fin}\left(\operatorname{width}\left(n\right)\right),\; (\operatorname{InTriangle}\left(i, j\right)) \Leftrightarrow ((\operatorname{val}\left(i\right) + 1 \le \operatorname{val}\left(j\right) + 1) \land (\operatorname{val}\left(j\right) + 1 \le 2 \cdot n - \left(\operatorname{val}\left(i\right) + 1\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Latin/MaximalASMBoundary.inTriangle_iff_oneBased` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Arvind Ayyer, Roger E. Behrend, Ilse Fischer (2020). *Extreme diagonally and antidiagonally symmetric alternating sign matrices of odd order*. DOI: [10.48550/arXiv.1611.03823](https://doi.org/10.48550/arXiv.1611.03823). URL: <https://arxiv.org/abs/1611.03823v2>.

*Commentary.*

An AST has rows indexed by Fin n and zero-extended columns indexed by Fin (2n−1). InTriangle is the zero-based support condition. All positions outside it have integer entry zero.

**Theorem 1.2 (The source AST conditions).**

$$\forall n \in \mathrm{Nat},\; \forall T \in \operatorname{Grid}\left(n, \operatorname{width}\left(n\right)\right),\; (\operatorname{IsAST}\left(T\right)) \Leftrightarrow ((\operatorname{AlternatingRows}\left(T\right)) \land ((\operatorname{TriangularSupport}\left(T\right)) \land (\forall j \in \operatorname{Fin}\left(\operatorname{width}\left(n\right)\right),\; \operatorname{TopOne}\left(\lambda i: \operatorname{Fin}\left(n\right). (\operatorname{T}\left(i, j\right))\right))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Latin/MaximalASMBoundary.isAST_iff_source` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Arvind Ayyer, Roger E. Behrend, Ilse Fischer (2020). *Extreme diagonally and antidiagonally symmetric alternating sign matrices of odd order*. DOI: [10.48550/arXiv.1611.03823](https://doi.org/10.48550/arXiv.1611.03823). URL: <https://arxiv.org/abs/1611.03823v2>.

*Acknowledgement.* Moritz Gangl (2026). *Alternating sign matrices and alternating sign triangles with prescribed zero boundaries*. DOI: [10.48550/arXiv.2612.28892](https://doi.org/10.48550/arXiv.2612.28892). URL: <https://arxiv.org/abs/2612.28892v1>.

*Commentary.*

AlternatingRows requires signed entries, alternating nonzero entries in rows and columns and unit row sums. TriangularSupport is zero extension and TopOne requires the first nonzero column entry to be one, wherever it exists. The redundant zero-or-one column-sum field follows from signed alternation and this topmost condition.

**Theorem 1.3 (The source ASM conditions).**

$$\forall n \in \mathrm{Nat},\; \forall A \in \operatorname{Grid}\left(n, n\right),\; (\operatorname{IsASM}\left(A\right)) \Leftrightarrow ((\forall i \in \operatorname{Fin}\left(n\right),\; \forall j \in \operatorname{Fin}\left(n\right),\; \operatorname{Signed}\left(\operatorname{A}\left(i, j\right)\right)) \land ((\forall i \in \operatorname{Fin}\left(n\right),\; (\operatorname{Alternates}\left(\operatorname{A}\left(i\right)\right)) \land (\operatorname{OneEndpoints}\left(\operatorname{A}\left(i\right)\right))) \land (\forall j \in \operatorname{Fin}\left(n\right),\; (\operatorname{Alternates}\left(\lambda i: \operatorname{Fin}\left(n\right). (\operatorname{A}\left(i, j\right))\right)) \land (\operatorname{OneEndpoints}\left(\lambda i: \operatorname{Fin}\left(n\right). (\operatorname{A}\left(i, j\right))\right)))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Latin/MaximalASMBoundary.isASM_iff_source` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Moritz Gangl (2026). *Alternating sign matrices and alternating sign triangles with prescribed zero boundaries*. DOI: [10.48550/arXiv.2612.28892](https://doi.org/10.48550/arXiv.2612.28892). URL: <https://arxiv.org/abs/2612.28892v1>.

*Commentary.*

The square carrier is Grid(n,n), with entries in the integers and indices in Fin n. Signed is membership in {−1,0,1}, Alternates compares consecutive nonzero entries and OneEndpoints means a nonempty line with first and last nonzero entries both one. Unit sums of signed alternating lines are equivalent to this endpoint condition.

**Theorem 1.4 (Exact matrix boundaries).**

$$\forall n \in \mathrm{Nat},\; \forall l \in \mathrm{Nat},\; \forall r \in \mathrm{Nat},\; (1 \le n) \Rightarrow ((l + r = n - 1) \Rightarrow (\forall A \in \operatorname{Grid}\left(n, n\right),\; (\operatorname{IsASM}\left(A\right)) \Rightarrow ((\operatorname{ASMLeft}\left(A, l\right)) \Rightarrow ((\operatorname{ASMRight}\left(A, r\right)) \Rightarrow ((\operatorname{ExactSize}\left(\operatorname{ASMLeft}\left(A\right), l\right)) \land (\operatorname{ExactSize}\left(\operatorname{ASMRight}\left(A\right), r\right)))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Latin/MaximalASMBoundary.asm_exact_boundary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ilse Fischer (2018). *Enumeration of alternating sign triangles using a constant term approach*. DOI: [10.48550/arXiv.1804.03630](https://doi.org/10.48550/arXiv.1804.03630). URL: <https://arxiv.org/abs/1804.03630v1>.

*Acknowledgement.* Moritz Gangl (2026). *Alternating sign matrices and alternating sign triangles with prescribed zero boundaries*. DOI: [10.48550/arXiv.2612.28892](https://doi.org/10.48550/arXiv.2612.28892). URL: <https://arxiv.org/abs/2612.28892v1>.

*Commentary.*

ASMLeft and ASMRight respectively impose zeros on zero-based positions i,j satisfying i+j<l and n+i≤j+r. The greatest possible size is expressed by ExactSize. On this slice every nonzero entry in the first row is in the sole remaining column, so neither zero corner can be enlarged.

**Theorem 1.5 (Exact triangle boundaries).**

$$\forall n \in \mathrm{Nat},\; \forall l \in \mathrm{Nat},\; \forall r \in \mathrm{Nat},\; (1 \le n) \Rightarrow ((l + r = n - 1) \Rightarrow (\forall T \in \operatorname{Grid}\left(n, \operatorname{width}\left(n\right)\right),\; (\operatorname{IsAST}\left(T\right)) \Rightarrow ((\operatorname{ASTLeft}\left(T, l\right)) \Rightarrow ((\operatorname{ASTRight}\left(T, r\right)) \Rightarrow ((\operatorname{ExactSize}\left(\operatorname{ASTLeft}\left(T\right), l\right)) \land (\operatorname{ExactSize}\left(\operatorname{ASTRight}\left(T\right), r\right)))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Latin/MaximalASMBoundary.ast_exact_boundary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ilse Fischer (2018). *Enumeration of alternating sign triangles using a constant term approach*. DOI: [10.48550/arXiv.1804.03630](https://doi.org/10.48550/arXiv.1804.03630). URL: <https://arxiv.org/abs/1804.03630v1>.

*Acknowledgement.* Moritz Gangl (2026). *Alternating sign matrices and alternating sign triangles with prescribed zero boundaries*. DOI: [10.48550/arXiv.2612.28892](https://doi.org/10.48550/arXiv.2612.28892). URL: <https://arxiv.org/abs/2612.28892v1>.

*Commentary.*

ASTLeft and ASTRight require all entries in the first l and last r columns to vanish. After cropping those columns, n columns remain. Their sums are at most one and their total is n, hence each has sum one. In particular both end columns of the retained window prevent either margin from increasing.

**Definition 1.6 (Gangl's maximal-boundary bijection).**

$$\forall n \in \mathrm{Nat},\; \forall l \in \mathrm{Nat},\; \forall r \in \mathrm{Nat},\; (1 \le n) \Rightarrow ((l + r = n - 1) \Rightarrow (\operatorname{ASTBoundary}\left(n, l, r\right) \equiv \operatorname{ASMBoundary}\left(n, l, r\right)))$$

*Formalization.* `D5/S3/Combinatorics/Latin/MaximalASMBoundary.exactBoundaryEquiv` (`✓ std3`).

*Citation.* Moritz Gangl (2026). *Alternating sign matrices and alternating sign triangles with prescribed zero boundaries*. DOI: [10.48550/arXiv.2612.28892](https://doi.org/10.48550/arXiv.2612.28892). URL: <https://arxiv.org/abs/2612.28892v1>.

*Commentary.*

ASTBoundary and ASMBoundary are subtypes with the respective source conditions and both ExactSize predicates. The forward map toASM crops the left and right zero columns and rotates the resulting square by 180 degrees. Its inverse toAST rotates back and pads with zero columns. The triangular support complement corresponds to the two matrix zero corners. The two membership proofs and inverse identities therefore give an equivalence.

**Theorem 1.7 (Inversion under the half-turn).**

$$\forall n \in \mathrm{Nat},\; \forall w \in \mathrm{Nat},\; \forall A \in \operatorname{Grid}\left(n, w\right),\; \operatorname{inversion}\left(\operatorname{rotate}\left(A\right)\right) = \operatorname{inversion}\left(A\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Latin/MaximalASMBoundary.inversion_rotate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Arvind Ayyer, Roger E. Behrend, Ilse Fischer (2020). *Extreme diagonally and antidiagonally symmetric alternating sign matrices of odd order*. DOI: [10.48550/arXiv.1611.03823](https://doi.org/10.48550/arXiv.1611.03823). URL: <https://arxiv.org/abs/1611.03823v2>.

*Commentary.*

For an n by w integer array, inversion sums the products A(i,j) A(k,h) over i<k and h≤j. This is the weak column inequality of Ayyer–Behrend–Fischer Section 5.4. Reversal of both index orders and exchange of the two summand positions gives a permutation of the contributing ordered pairs. Commutativity of integer multiplication preserves each term.

**Theorem 1.8 (Inversion under deletion of zero columns).**

$$\forall n \in \mathrm{Nat},\; \forall w \in \mathrm{Nat},\; \forall W \in \mathrm{Nat},\; \forall e \in \operatorname{OrderEmbedding}\left(\operatorname{Fin}\left(w\right), \operatorname{Fin}\left(W\right)\right),\; \forall A \in \operatorname{Grid}\left(n, W\right),\; (\forall i \in \operatorname{Fin}\left(n\right),\; \forall j \in \operatorname{Fin}\left(W\right),\; (\neg (j \in \operatorname{range}\left(e\right))) \Rightarrow (\operatorname{A}\left(i, j\right) = 0)) \Rightarrow (\operatorname{inversion}\left(\operatorname{crop}\left(e, A\right)\right) = \operatorname{inversion}\left(A\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Latin/MaximalASMBoundary.inversion_crop` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Arvind Ayyer, Roger E. Behrend, Ilse Fischer (2020). *Extreme diagonally and antidiagonally symmetric alternating sign matrices of odd order*. DOI: [10.48550/arXiv.1611.03823](https://doi.org/10.48550/arXiv.1611.03823). URL: <https://arxiv.org/abs/1611.03823v2>.

*Commentary.*

An order embedding of retained columns preserves the weak column inequality. Each product involving a deleted zero column vanishes. The sum over retained pairs therefore equals the full rectangular sum.

**Theorem 1.9 (Inversion on actual triangle cells).**

$$\forall n \in \mathrm{Nat},\; \forall T \in \operatorname{Grid}\left(n, \operatorname{width}\left(n\right)\right),\; (\operatorname{TriangularSupport}\left(T\right)) \Rightarrow (\operatorname{triangleInversion}\left(T\right) = \operatorname{inversion}\left(T\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Latin/MaximalASMBoundary.triangleInversion_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Arvind Ayyer, Roger E. Behrend, Ilse Fischer (2020). *Extreme diagonally and antidiagonally symmetric alternating sign matrices of odd order*. DOI: [10.48550/arXiv.1611.03823](https://doi.org/10.48550/arXiv.1611.03823). URL: <https://arxiv.org/abs/1611.03823v2>.

*Commentary.*

The triangular statistic sums only over the defined cells of the source triangle. Zero extension leaves the sum unchanged. The analogous identity for triangleMinusOnes follows because every extra rectangular entry is zero.

**Theorem 1.10 (Minus-one preservation by Gangl's map).**

$$\forall n \in \mathrm{Nat},\; \forall l \in \mathrm{Nat},\; \forall r \in \mathrm{Nat},\; (1 \le n) \Rightarrow ((l + r = n - 1) \Rightarrow (\forall T \in \operatorname{Grid}\left(n, \operatorname{width}\left(n\right)\right),\; (\operatorname{ASTLeft}\left(T, l\right)) \Rightarrow ((\operatorname{ASTRight}\left(T, r\right)) \Rightarrow (\operatorname{minusOnes}\left(\operatorname{toASM}\left(l, r, T\right)\right) = \operatorname{minusOnes}\left(T\right)))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Latin/MaximalASMBoundary.minusOnes_toASM` (`✓ std3`). ∎

*Citation.* Moritz Gangl (2026). *Alternating sign matrices and alternating sign triangles with prescribed zero boundaries*. DOI: [10.48550/arXiv.2612.28892](https://doi.org/10.48550/arXiv.2612.28892). URL: <https://arxiv.org/abs/2612.28892v1>.

*Commentary.*

The rectangular minus-one count is the sum of the indicators of entries equal to minus one. The deleted columns contain only zeros and the half-turn permutes entries. This is Gangl Lemma 2.1's weight-preservation claim.

**Theorem 1.11 (Inversion preservation by Gangl's map).**

$$\forall n \in \mathrm{Nat},\; \forall l \in \mathrm{Nat},\; \forall r \in \mathrm{Nat},\; (1 \le n) \Rightarrow ((l + r = n - 1) \Rightarrow (\forall T \in \operatorname{Grid}\left(n, \operatorname{width}\left(n\right)\right),\; (\operatorname{ASTLeft}\left(T, l\right)) \Rightarrow ((\operatorname{ASTRight}\left(T, r\right)) \Rightarrow (\operatorname{inversion}\left(\operatorname{toASM}\left(l, r, T\right)\right) = \operatorname{inversion}\left(T\right)))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Latin/MaximalASMBoundary.inversion_toASM` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Moritz Gangl (2026). *Alternating sign matrices and alternating sign triangles with prescribed zero boundaries*. DOI: [10.48550/arXiv.2612.28892](https://doi.org/10.48550/arXiv.2612.28892). URL: <https://arxiv.org/abs/2612.28892v1>.

*Acknowledgement.* Arvind Ayyer, Roger E. Behrend, Ilse Fischer (2020). *Extreme diagonally and antidiagonally symmetric alternating sign matrices of odd order*. DOI: [10.48550/arXiv.1611.03823](https://doi.org/10.48550/arXiv.1611.03823). URL: <https://arxiv.org/abs/1611.03823v2>.

*Commentary.*

The composition of zero-column deletion and a half-turn preserves the ABF inversion sum. The theorem works already for rectangular zero-extended arrays with the specified zero margins. For an AST, triangleInversion_eq identifies this with the published statistic.

**Definition 1.12 (Equivalence of exact joint fibers).**

$$\forall n \in \mathrm{Nat},\; \forall l \in \mathrm{Nat},\; \forall r \in \mathrm{Nat},\; (1 \le n) \Rightarrow ((l + r = n - 1) \Rightarrow (\forall m \in \mathbb{Z},\; \forall k \in \mathbb{Z},\; \operatorname{ASTFiber}\left(n, l, r, m, k\right) \equiv \operatorname{ASMFiber}\left(n, l, r, m, k\right)))$$

*Formalization.* `D5/S3/Combinatorics/Latin/MaximalASMBoundary.maximalBoundaryFiberEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ilse Fischer (2018). *Enumeration of alternating sign triangles using a constant term approach*. DOI: [10.48550/arXiv.1804.03630](https://doi.org/10.48550/arXiv.1804.03630). URL: <https://arxiv.org/abs/1804.03630v1>.

*Acknowledgement.* Moritz Gangl (2026). *Alternating sign matrices and alternating sign triangles with prescribed zero boundaries*. DOI: [10.48550/arXiv.2612.28892](https://doi.org/10.48550/arXiv.2612.28892). URL: <https://arxiv.org/abs/2612.28892v1>.

*Acknowledgement.* Arvind Ayyer, Roger E. Behrend, Ilse Fischer (2020). *Extreme diagonally and antidiagonally symmetric alternating sign matrices of odd order*. DOI: [10.48550/arXiv.1611.03823](https://doi.org/10.48550/arXiv.1611.03823). URL: <https://arxiv.org/abs/1611.03823v2>.

*Commentary.*

ASTFiber(n,l,r,m,k) consists of ASTBoundary elements whose triangleMinusOnes is m and triangleInversion is k. ASMFiber uses minusOnes and inversion on ASMBoundary. Both weights are integers. Restricting Gangl's equivalence using both preservation identities gives mutually inverse maps on these fibers, including empty fibers.

**Theorem 1.13 (Equality of all joint fibers on the maximal boundary).**

$$\forall n \in \mathrm{Nat},\; \forall l \in \mathrm{Nat},\; \forall r \in \mathrm{Nat},\; (1 \le n) \Rightarrow ((l + r = n - 1) \Rightarrow (\forall m \in \mathbb{Z},\; \forall k \in \mathbb{Z},\; \operatorname{NatCard}\left(\operatorname{ASTFiber}\left(n, l, r, m, k\right)\right) = \operatorname{NatCard}\left(\operatorname{ASMFiber}\left(n, l, r, m, k\right)\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Latin/MaximalASMBoundary.maximalBoundary_counts` (`✓ std3`). ∎

*Resolves.* `Problems/behrend-fischer-2018-maximal-boundary-four-statistic-asm-ast` (proved) by `D5/S3/Combinatorics/Latin/MaximalASMBoundary.maximalBoundary_counts`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"behrend-fischer-2018-maximal-boundary-four-statistic-asm-ast","declaration_gid":"D5/S3/Combinatorics/Latin/MaximalASMBoundary.maximalBoundary_counts","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Ilse Fischer (2018). *Enumeration of alternating sign triangles using a constant term approach*. DOI: [10.48550/arXiv.1804.03630](https://doi.org/10.48550/arXiv.1804.03630). URL: <https://arxiv.org/abs/1804.03630v1>.

*Acknowledgement.* Moritz Gangl (2026). *Alternating sign matrices and alternating sign triangles with prescribed zero boundaries*. DOI: [10.48550/arXiv.2612.28892](https://doi.org/10.48550/arXiv.2612.28892). URL: <https://arxiv.org/abs/2612.28892v1>.

*Acknowledgement.* Arvind Ayyer, Roger E. Behrend, Ilse Fischer (2020). *Extreme diagonally and antidiagonally symmetric alternating sign matrices of odd order*. DOI: [10.48550/arXiv.1611.03823](https://doi.org/10.48550/arXiv.1611.03823). URL: <https://arxiv.org/abs/1611.03823v2>.

*Commentary.*

For every n≥1, natural l,r with l+r=n−1, and integers m,k, the two finite cardinalities agree for the exact four statistics (l,r,m,k). Each carrier is finite because signed arrays inject entrywise into finite products of a three-element type. The equality follows from the induced equivalence. This resolves the maximal-boundary restriction of the conjecture recorded in Fischer Section 8. Smaller boundary sums and the separate statistic rho are outside this assertion.

## References

- Truth anchor: `D5/S3/Combinatorics/Latin/MaximalASMBoundary.asm_exact_boundary`
- Truth anchor: `D5/S3/Combinatorics/Latin/MaximalASMBoundary.ast_exact_boundary`
- Truth anchor: `D5/S3/Combinatorics/Latin/MaximalASMBoundary.exactBoundaryEquiv`
- Truth anchor: `D5/S3/Combinatorics/Latin/MaximalASMBoundary.inTriangle_iff_oneBased`
- Truth anchor: `D5/S3/Combinatorics/Latin/MaximalASMBoundary.inversion_crop`
- Truth anchor: `D5/S3/Combinatorics/Latin/MaximalASMBoundary.inversion_rotate`
- Truth anchor: `D5/S3/Combinatorics/Latin/MaximalASMBoundary.inversion_toASM`
- Truth anchor: `D5/S3/Combinatorics/Latin/MaximalASMBoundary.isASM_iff_source`
- Truth anchor: `D5/S3/Combinatorics/Latin/MaximalASMBoundary.isAST_iff_source`
- Truth anchor: `D5/S3/Combinatorics/Latin/MaximalASMBoundary.maximalBoundaryFiberEquiv`
- Truth anchor: `D5/S3/Combinatorics/Latin/MaximalASMBoundary.maximalBoundary_counts`
- Truth anchor: `D5/S3/Combinatorics/Latin/MaximalASMBoundary.minusOnes_toASM`
- Truth anchor: `D5/S3/Combinatorics/Latin/MaximalASMBoundary.triangleInversion_eq`
- Dependency: [D5/S3/Combinatorics/Latin/AlternatingSignMargins](AlternatingSignMargins.md)
