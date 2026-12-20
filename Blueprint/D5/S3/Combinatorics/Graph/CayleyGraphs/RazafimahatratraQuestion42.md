# The zero eigenvalue in Question 4.2

## Abstract

The adjacency matrix of Razafimahatratra's PSL₂ Cayley digraph has zero as an eigenvalue in every odd characteristic.

**Definition 1.1 (Upper triangular transvection).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/RazafimahatratraQuestion42.upperSL`

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyGraphs/RazafimahatratraQuestion42.upperSL` (`✓ std3`).

*Citation.* Andriaherimanana Sarobidy Razafimahatratra (2026). *An infinite family of non-diagonalizable vertex-primitive arc-transitive digraphs*. DOI: [10.48550/arXiv.2612.10138](https://doi.org/10.48550/arXiv.2612.10138). URL: <https://arxiv.org/abs/2612.10138v1>.

*Commentary.*

For a field F and t in F, upperSL F t is the determinant-one matrix with rows (1,t) and (0,1).

**Definition 1.2 (Projective class of the transvection).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/RazafimahatratraQuestion42.upper`

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyGraphs/RazafimahatratraQuestion42.upper` (`✓ std3`).

*Citation.* Andriaherimanana Sarobidy Razafimahatratra (2026). *An infinite family of non-diagonalizable vertex-primitive arc-transitive digraphs*. DOI: [10.48550/arXiv.2612.10138](https://doi.org/10.48550/arXiv.2612.10138). URL: <https://arxiv.org/abs/2612.10138v1>.

*Commentary.*

The element upper F t is the image of upperSL F t in the quotient of SL₂(F) by its center. Section 2 takes h = upper F 1.

**Definition 1.3 (Three connection families).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/RazafimahatratraQuestion42.connection`

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyGraphs/RazafimahatratraQuestion42.connection` (`✓ std3`).

*Citation.* Andriaherimanana Sarobidy Razafimahatratra (2026). *An infinite family of non-diagonalizable vertex-primitive arc-transitive digraphs*. DOI: [10.48550/arXiv.2612.10138](https://doi.org/10.48550/arXiv.2612.10138). URL: <https://arxiv.org/abs/2612.10138v1>.

*Commentary.*

For an element h of a group G, connection h is the subset of G × G consisting of (x,x⁻¹), (x,x²), and ((x²)⁻¹,x⁻¹) for each x conjugate to h. These are the diagonal conjugation orbit of (h,h⁻¹) and its two images under ψ(g,k) = (k⁻¹,k⁻¹g). Membership is a disjunction of three equalities, so repeated pairs contribute once.

**Definition 1.4 (The source connection set).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/RazafimahatratraQuestion42.generators`

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyGraphs/RazafimahatratraQuestion42.generators` (`✓ std3`).

*Citation.* Andriaherimanana Sarobidy Razafimahatratra (2026). *An infinite family of non-diagonalizable vertex-primitive arc-transitive digraphs*. DOI: [10.48550/arXiv.2612.10138](https://doi.org/10.48550/arXiv.2612.10138). URL: <https://arxiv.org/abs/2612.10138v1>.

*Commentary.*

The set generators F is connection (upper F 1) in PSL₂(F) × PSL₂(F). In characteristic three, x³ = 1 for every conjugate x of h, so all three pair expressions coincide.

**Definition 1.5 (Arc orientation).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/RazafimahatratraQuestion42.arc`

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyGraphs/RazafimahatratraQuestion42.arc` (`✓ std3`).

*Citation.* Andriaherimanana Sarobidy Razafimahatratra (2026). *An infinite family of non-diagonalizable vertex-primitive arc-transitive digraphs*. DOI: [10.48550/arXiv.2612.10138](https://doi.org/10.48550/arXiv.2612.10138). URL: <https://arxiv.org/abs/2612.10138v1>.

*Commentary.*

There is an arc from u to v precisely when v u⁻¹ belongs to the connection set.

**Definition 1.6 (Complex adjacency matrix).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/RazafimahatratraQuestion42.adjacencyMatrix`

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyGraphs/RazafimahatratraQuestion42.adjacencyMatrix` (`✓ std3`).

*Citation.* Andriaherimanana Sarobidy Razafimahatratra (2026). *An infinite family of non-diagonalizable vertex-primitive arc-transitive digraphs*. DOI: [10.48550/arXiv.2612.10138](https://doi.org/10.48550/arXiv.2612.10138). URL: <https://arxiv.org/abs/2612.10138v1>.

*Commentary.*

Rows are sources u and columns are targets v. The entry at (u,v) is 1 when arc C u v holds and 0 otherwise. Matrix multiplication on a column f is the outgoing sum of f(cu) over c in C.

**Theorem 1.7 (Zero is an eigenvalue).**

$$\forall F \in Type,\; [\operatorname{Field}\left(F\right)] [\operatorname{Finite}\left(F\right)] \operatorname{Odd}\left(\operatorname{ringChar}\left(F\right)\right) \Rightarrow \exists f \in \operatorname{PSL}\left(2, F\right) \times \operatorname{PSL}\left(2, F\right) \to \mathbb{C},\; f \neq 0 \land \operatorname{mulVec}\left(\operatorname{adjacencyMatrix}\left(\operatorname{generators}\left(F\right)\right), f\right) = 0$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/RazafimahatratraQuestion42.result` (`✓ std3`). ∎

*Resolves.* `Problems/razafimahatratra-2026-question-42-zero-eigenvalue` (proved) by `D5/S3/Combinatorics/Graph/CayleyGraphs/RazafimahatratraQuestion42.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"razafimahatratra-2026-question-42-zero-eigenvalue","declaration_gid":"D5/S3/Combinatorics/Graph/CayleyGraphs/RazafimahatratraQuestion42.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Andriaherimanana Sarobidy Razafimahatratra (2026). *An infinite family of non-diagonalizable vertex-primitive arc-transitive digraphs*. DOI: [10.48550/arXiv.2612.10138](https://doi.org/10.48550/arXiv.2612.10138). URL: <https://arxiv.org/abs/2612.10138v1>.

*Commentary.*

The first clause of Question 4.2 asks whether zero is an eigenvalue provided that the digraph is non-diagonalizable. The conclusion holds for every finite field F with Odd (ringChar F), including both odd residue classes of |F| modulo four. Matrix.mulVec uses Fintype.ofFinite on the vertex pair type. The theorem supplies a nonzero complex column f with product zero.

PSL₂(F) acts doubly transitively on the projective line. The connection set is stable under simultaneous conjugation. Its first components are conjugate to the upper triangular transvections with parameter 1 or −2, each fixing exactly the line spanned by (1,0). Odd characteristic ensures −2 is nonzero. The fixed-point count theorem supplies a nonzero vector annihilated by outgoing adjacency, and summing by the change of variables v = cu identifies that operator with Matrix.mulVec.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/RazafimahatratraQuestion42.adjacencyMatrix`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/RazafimahatratraQuestion42.arc`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/RazafimahatratraQuestion42.connection`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/RazafimahatratraQuestion42.generators`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/RazafimahatratraQuestion42.result`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/RazafimahatratraQuestion42.upper`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/RazafimahatratraQuestion42.upperSL`
- Dependency: [D5/S3/Combinatorics/Graph/CayleyGraphs/FixedPointKernel](FixedPointKernel.md)
