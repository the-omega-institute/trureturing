# The ordinary distance spectrum of a C-graph

## Abstract

The ordinary distance polynomial and bounded integrality criterion for recursive C-graphs.

**Definition 1.1 (Creation-block coordinates).**

$$\operatorname{chronologicalCoordinates}\left(alpha\right): \operatorname{Vertices}\left(\operatorname{reverse}\left(alpha\right)\right) \mapsto \operatorname{Sigma}\left(\operatorname{Fin}\left(\operatorname{length}\left(alpha\right)\right), \operatorname{Fin}\left(alpha_{i}\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/MandalMannaCGraphDistance.chronologicalCoordinates` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Santanu Mandal and Pallabi Manna (2026). *The Distance Laplacian and Distance Signless Laplacian Spectra of C-Graphs*. DOI: [10.48550/arXiv.2610.08599](https://doi.org/10.48550/arXiv.2610.08599). URL: <https://arxiv.org/abs/2610.08599v1>.

*Commentary.*

A vertex is sent to its zero-based creation index and its position in that block. The recursive carrier follows Mandal and Manna, §1, page 2.

**Definition 1.2 (Distance within a creation block).**

$$\operatorname{cNat}\left(m, i\right) = (\operatorname{if}\left(\right) \operatorname{mod}\left(m - 1 - i, 2\right) = 0 \operatorname{then}\left(\right) 2 \operatorname{else}\left(\right) 1)$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/MandalMannaCGraphDistance.cNat` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Santanu Mandal and Pallabi Manna (2026). *The Distance Laplacian and Distance Signless Laplacian Spectra of C-Graphs*. DOI: [10.48550/arXiv.2610.08599](https://doi.org/10.48550/arXiv.2610.08599). URL: <https://arxiv.org/abs/2610.08599v1>.

*Commentary.*

For m blocks and zero-based index i, distinct vertices in block i have distance two when m − 1 − i is even and one otherwise. Theorem 4.3 identifies the even-m weights in the diagonal of the signless quotient. Counting complements in the native recursion gives the odd-m case.

**Definition 1.3 (Distance between creation blocks).**

$$\operatorname{rNat}\left(m, i\right) = 3 - \operatorname{cNat}\left(m, i\right)$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/MandalMannaCGraphDistance.rNat` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Santanu Mandal and Pallabi Manna (2026). *The Distance Laplacian and Distance Signless Laplacian Spectra of C-Graphs*. DOI: [10.48550/arXiv.2610.08599](https://doi.org/10.48550/arXiv.2610.08599). URL: <https://arxiv.org/abs/2610.08599v1>.

*Commentary.*

Subtract the within-block distance from three and evaluate at the later block. Proposition 4.2 gives the later-block formula at even m.

**Definition 1.4 (Distance in creation-block coordinates).**

$$\operatorname{blockDistance}\left(a, c, r, u, v\right) = (\operatorname{if}\left(\right) u = v \operatorname{then}\left(\right) 0 \operatorname{else}\left(\right) (\operatorname{if}\left(\right) \operatorname{block}\left(u\right) = \operatorname{block}\left(v\right) \operatorname{then}\left(\right) \operatorname{c}\left(\operatorname{block}\left(u\right)\right) \operatorname{else}\left(\right) \operatorname{r}\left(\operatorname{max}\left(\operatorname{block}\left(u\right), \operatorname{block}\left(v\right)\right)\right)))$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/MandalMannaCGraphDistance.blockDistance` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Santanu Mandal and Pallabi Manna (2026). *The Distance Laplacian and Distance Signless Laplacian Spectra of C-Graphs*. DOI: [10.48550/arXiv.2610.08599](https://doi.org/10.48550/arXiv.2610.08599). URL: <https://arxiv.org/abs/2610.08599v1>.

*Commentary.*

The diagonal is zero. Distinct vertices in the same block use its within-block weight. Vertices in different blocks use the cross-block weight at the later index.

**Definition 1.5 (Rational distance matrix).**

$$\operatorname{nativeDistance}\left(alpha, u, v\right) = \operatorname{cast}\left(\operatorname{dist}\left(\operatorname{cGraph}\left(alpha\right), u, v\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/MandalMannaCGraphDistance.nativeDistance` (`✓ std3`).

*Citation.* Pallabi Manna; Santanu Mandal; Fernando C. Tura (2026). *The Spectral Theory of Cographs: A Survey, Organized by Graph Matrix*. URL: <https://arxiv.org/pdf/2611.06981v1#page=22>.

*Commentary.*

Each entry is the rational cast of the graph's shortest-path edge count. The survey defines the ordinary distance matrix in §6.

**Definition 1.6 (Ordinary-distance quotient).**

$$\operatorname{Q}\left(a, c, r, i, j\right) = (\operatorname{if}\left(\right) i = j \operatorname{then}\left(\right) \left(\operatorname{a}\left(i\right) - 1\right) \cdot \operatorname{c}\left(\operatorname{val}\left(i\right)\right) \operatorname{else}\left(\right) \operatorname{a}\left(j\right) \cdot \operatorname{r}\left(\operatorname{max}\left(\operatorname{val}\left(i\right), \operatorname{val}\left(j\right)\right)\right))$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/MandalMannaCGraphDistance.Q` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Santanu Mandal and Pallabi Manna (2026). *The Distance Laplacian and Distance Signless Laplacian Spectra of C-Graphs*. DOI: [10.48550/arXiv.2610.08599](https://doi.org/10.48550/arXiv.2610.08599). URL: <https://arxiv.org/abs/2610.08599v1>.

*Commentary.*

For sizes α, the diagonal is (αᵢ − 1)cᵢ. The entry at i ≠ j is αⱼ rₘₐₓ₍ᵢ,ⱼ₎. The size is that of the column block. For even m this is the distance contribution to Mandal and Manna's signless quotient in Theorem 4.3.

**Definition 1.7 (Real distance matrix).**

$$\operatorname{realDistance}\left(alpha, u, v\right) = \operatorname{cast}\left(\operatorname{dist}\left(\operatorname{cGraph}\left(alpha\right), u, v\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/MandalMannaCGraphDistance.realDistance` (`✓ std3`).

*Citation.* Pallabi Manna; Santanu Mandal; Fernando C. Tura (2026). *The Spectral Theory of Cographs: A Survey, Organized by Graph Matrix*. URL: <https://arxiv.org/pdf/2611.06981v1#page=22>.

*Commentary.*

The same shortest-path edge counts are cast to the reals. The survey defines the ordinary distance matrix in §6.

**Definition 1.8 (Bound for absolute eigenvalues).**

$$\operatorname{orderBound}\left(alpha\right) = 2 \cdot (\sum_{i: \operatorname{Fin}\left(\operatorname{length}\left(alpha\right)\right)} alpha_{i} - 1)$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/MandalMannaCGraphDistance.orderBound` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For N equal to the sum of the block sizes, the bound is 2(N − 1). There are at most N − 1 off-diagonal terms of size at most two in each row.

**Definition 1.9 (Bounded integer lattice polynomial).**

$$\operatorname{lattice}\left(B, m\right) = \prod_{k: \operatorname{Icc}\left(-B, B\right)} (x - k)^{m}$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/MandalMannaCGraphDistance.lattice` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Multiply (x − k)ᵐ for all integers k in the closed interval [−B, B]. The exponent m allows any quotient root multiplicity up to its degree.

**Definition 1.10 (Quotient continuant).**

$$\operatorname{quotientP}\left(alpha\right) = \prod_{i: \operatorname{Fin}\left(\operatorname{length}\left(alpha\right)\right)} alpha_{i} \cdot \operatorname{continuant}\left(d, s, \operatorname{length}\left(alpha\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/MandalMannaCGraphDistance.quotientP` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For one-based indices write bᵢ = (x + cᵢ)/αᵢ − cᵢ. For i < m use dᵢ = bᵢ + bᵢ₊₁ + 2rᵢ₊₁ and sᵢ = −bᵢ₊₁ − rᵢ₊₁, with dₘ = bₘ. Set K₀ = 1 and K₁ = d₁, with Kᵢ = dᵢKᵢ₋₁ − sᵢ₋₁²Kᵢ₋₂ for i ≥ 2. Multiplying Kₘ by the product of the αᵢ gives P.

**Definition 1.11 (Block-local characteristic factors).**

$$\operatorname{localP}\left(alpha\right) = \prod_{i: \operatorname{Fin}\left(\operatorname{length}\left(alpha\right)\right)} (x + \operatorname{cNat}\left(\operatorname{length}\left(alpha\right), \operatorname{val}\left(i\right)\right))^{alpha_{i} - 1}$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/MandalMannaCGraphDistance.localP` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Pallabi Manna; Santanu Mandal; Fernando C. Tura (2026). *The Spectral Theory of Cographs: A Survey, Organized by Graph Matrix*. URL: <https://arxiv.org/pdf/2611.06981v1#page=22>.

*Commentary.*

The factor from block i is (x + cᵢ) to the power αᵢ − 1. The product counts each block's multiplicity, including when two blocks or the quotient contribute the same root.

**Theorem 1.12 (Ordinary distance polynomial and integrality).**

$$(\forall alpha \in \operatorname{List}\left(\mathbb{N}\right),\; (2 \leq \operatorname{length}\left(alpha\right)) \Rightarrow \left((\forall i \in \operatorname{Fin}\left(\operatorname{length}\left(alpha\right)\right),\; 0 < alpha_{i}) \Rightarrow \left((\operatorname{Connected}\left(\operatorname{cGraph}\left(alpha\right)\right)) \land ((\forall u \in \operatorname{Vertices}\left(\operatorname{reverse}\left(alpha\right)\right),\; \forall v \in \operatorname{Vertices}\left(\operatorname{reverse}\left(alpha\right)\right),\; \operatorname{dist}\left(\operatorname{cGraph}\left(alpha\right), u, v\right) = \operatorname{blockDistance}\left(alpha, \operatorname{cNat}\left(\operatorname{length}\left(alpha\right)\right), \operatorname{rNat}\left(\operatorname{length}\left(alpha\right)\right), \operatorname{chronologicalCoordinates}\left(alpha, u\right), \operatorname{chronologicalCoordinates}\left(alpha, v\right)\right)) \land ((\forall i \in \operatorname{Fin}\left(\operatorname{length}\left(alpha\right)\right),\; \forall j \in \operatorname{Fin}\left(\operatorname{length}\left(alpha\right)\right),\; \operatorname{Q}\left(alpha, \operatorname{cNat}\left(\operatorname{length}\left(alpha\right)\right), \operatorname{rNat}\left(\operatorname{length}\left(alpha\right)\right)\right)\left(i, j\right) = (\operatorname{if}\left(\right) i = j \operatorname{then}\left(\right) \left(alpha_{i} - 1\right) \cdot \operatorname{cNat}\left(\operatorname{length}\left(alpha\right), \operatorname{val}\left(i\right)\right) \operatorname{else}\left(\right) alpha_{j} \cdot \operatorname{rNat}\left(\operatorname{length}\left(alpha\right), \operatorname{max}\left(\operatorname{val}\left(i\right), \operatorname{val}\left(j\right)\right)\right))) \land ((\operatorname{charpoly}\left(\operatorname{Q}\left(alpha, \operatorname{cNat}\left(\operatorname{length}\left(alpha\right)\right), \operatorname{rNat}\left(\operatorname{length}\left(alpha\right)\right)\right)\right) = \operatorname{quotientP}\left(alpha\right)) \land ((\operatorname{charpoly}\left(\operatorname{nativeDistance}\left(alpha\right)\right) = \operatorname{quotientP}\left(alpha\right) \cdot \operatorname{localP}\left(alpha\right)) \land ((\forall x \in \mathbb{R},\; (\operatorname{HasEigenvalue}\left(\operatorname{toLin}\left(\operatorname{realDistance}\left(alpha\right)\right), x\right)) \Rightarrow \left(\exists k \in \mathbb{Z},\; x = \operatorname{cast}\left(k\right)\right)) \Leftrightarrow (\operatorname{quotientP}\left(alpha\right) \mid \operatorname{lattice}\left(\operatorname{orderBound}\left(alpha\right), \operatorname{length}\left(alpha\right)\right)))))))\right)\right)) \land (\forall n \in \mathbb{N},\; (\operatorname{Connected}\left(\operatorname{cGraph}\left([n]\right)\right)) \Rightarrow \left((\operatorname{charpoly}\left(\operatorname{nativeDistance}\left([n]\right)\right) = X) \land (\forall x \in \mathbb{R},\; (\operatorname{HasEigenvalue}\left(\operatorname{toLin}\left(\operatorname{realDistance}\left([n]\right)\right), x\right)) \Rightarrow \left(\exists k \in \mathbb{Z},\; x = \operatorname{cast}\left(k\right)\right))\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/MandalMannaCGraphDistance.registered_result` (`✓ std3`). ∎

*Resolves.* `Problems/manna-mandal-tura-2026-cgraph-ordinary-distance` (proved) by `D5/S3/Combinatorics/SpectralGraph/MandalMannaCGraphDistance.registered_result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"manna-mandal-tura-2026-cgraph-ordinary-distance","declaration_gid":"D5/S3/Combinatorics/SpectralGraph/MandalMannaCGraphDistance.registered_result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Pallabi Manna; Santanu Mandal; Fernando C. Tura (2026). *The Spectral Theory of Cographs: A Survey, Organized by Graph Matrix*. URL: <https://arxiv.org/html/2611.06981v1#S14.Thmtheorem6>.

*Commentary.*

For positive creation sizes and at least two blocks, the final complement joins the last block to every earlier vertex. The native shortest paths have length at most two, and complement parity determines their entries.

Choose one vertex in each block. The block indicators and the coordinates of the remaining vertices give a determinant-one change of basis and a block-triangular matrix. Its diagonal blocks are the quotient and the diagonal of block-local eigenvalues.

Normalize each column of the quotient characteristic matrix by its block size. The adjacent-difference identities for the signless quotient then give the continuant over the rational polynomials. The real distance matrix is symmetric, and the quotient factor divides its split characteristic polynomial.

Every local root is an integer. The absolute bound and the quotient degree make integrality equivalent to divisibility by the bounded lattice polynomial. This is a finite coefficient criterion in the creation sizes.

For one creation block the graph is edgeless and is connected exactly at size one, where its polynomial is x and the spectrum is zero. The empty stage is disconnected. For C(2,1), the polynomial is (x − 2)(x + 1)², with a quotient and a local contribution at −1. For C(2,1,2), the polynomial is (x³ − 4x² − 10x + 4)(x + 2)² and 3 − √7 is a noninteger eigenvalue.

## References

- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/MandalMannaCGraphDistance.Q`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/MandalMannaCGraphDistance.blockDistance`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/MandalMannaCGraphDistance.cNat`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/MandalMannaCGraphDistance.chronologicalCoordinates`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/MandalMannaCGraphDistance.lattice`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/MandalMannaCGraphDistance.localP`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/MandalMannaCGraphDistance.nativeDistance`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/MandalMannaCGraphDistance.orderBound`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/MandalMannaCGraphDistance.quotientP`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/MandalMannaCGraphDistance.rNat`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/MandalMannaCGraphDistance.realDistance`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/MandalMannaCGraphDistance.registered_result`
- Dependency: [D5/S3/Combinatorics/SpectralGraph/MandalMannaDQDilworthRefutation](MandalMannaDQDilworthRefutation.md)
- Dependency: [D5/S3/Combinatorics/SpectralGraph/MandalMannaDQQuotientDeterminant](MandalMannaDQQuotientDeterminant.md)
