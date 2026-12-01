# The C-graph distance signless Laplacian quotient determinant

## Abstract

The C-graph signless distance quotient determinant reduces to weighted path matchings.

**Definition 1.1 (Within-block distance).**

$$\forall i: \mathbb{N}, \operatorname{c}\left(i\right) = (\operatorname{if} \operatorname{mod}\left(i, 2\right) = 0 \operatorname{then} 1 \operatorname{else} 2)$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/MandalMannaDQQuotientDeterminant.c` (`✓ std3`).

*Citation.* Santanu Mandal and Pallabi Manna (2026). *The Distance Laplacian and Distance Signless Laplacian Spectra of C-Graphs*. DOI: [10.48550/arXiv.2610.08599](https://doi.org/10.48550/arXiv.2610.08599). URL: <https://arxiv.org/abs/2610.08599v1>.

*Commentary.*

Zero-based even indices correspond to the source's odd blocks.

**Definition 1.2 (Distance to earlier blocks).**

$$\forall i: \mathbb{N}, \operatorname{r}\left(i\right) = 3 - \operatorname{c}\left(i\right)$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/MandalMannaDQQuotientDeterminant.r` (`✓ std3`).

*Citation.* Santanu Mandal and Pallabi Manna (2026). *The Distance Laplacian and Distance Signless Laplacian Spectra of C-Graphs*. DOI: [10.48550/arXiv.2610.08599](https://doi.org/10.48550/arXiv.2610.08599). URL: <https://arxiv.org/abs/2610.08599v1>.

*Commentary.*

The distance between distinct blocks is the value at the later index.

**Definition 1.3 (Block sizes on natural indices).**

$$\forall n: \mathbb{N}, \forall a: \operatorname{Fin}\left(n\right) \to \mathbb{N}, \forall i: \mathbb{N}, \operatorname{blockSizes}\left(a, i\right) = (\operatorname{if} i < n \operatorname{then} a\left(\operatorname{index}\left(i\right)\right) \operatorname{else} 0)$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/MandalMannaDQQuotientDeterminant.blockSizes` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Within range, index(i) is the element of Fin n with value i.

**Definition 1.4 (Transmission from block distances).**

$$\forall n: \mathbb{N}, \forall a: \mathbb{N} \to \mathbb{N}, \forall i: \mathbb{N}, \operatorname{transmission}\left(n, a, i\right) = \left((a\left(i\right): \mathbb{Q}) - 1\right) \cdot \operatorname{c}\left(i\right) + \sum_{j: \mathbb{N}, j < n} (\operatorname{if} i = j \operatorname{then} 0 \operatorname{else} (a\left(j\right): \mathbb{Q}) \cdot \operatorname{r}\left(\operatorname{max}\left(i, j\right)\right))$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/MandalMannaDQQuotientDeterminant.transmission` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Santanu Mandal and Pallabi Manna (2026). *The Distance Laplacian and Distance Signless Laplacian Spectra of C-Graphs*. DOI: [10.48550/arXiv.2610.08599](https://doi.org/10.48550/arXiv.2610.08599). URL: <https://arxiv.org/abs/2610.08599v1>.

*Commentary.*

The within-block contribution omits the chosen vertex. Each other block contributes its size times the cross-block distance.

**Definition 1.5 (Quotient matrix entries).**

$$\forall n: \mathbb{N}, \forall a: \mathbb{N} \to \mathbb{N}, \forall T: \mathbb{N} \to \mathbb{Q}, \forall i: \operatorname{Fin}\left(n\right), \forall j: \operatorname{Fin}\left(n\right), \operatorname{quotient}\left(n, a, T, i, j\right) = \operatorname{C}\left((\operatorname{if} i = j \operatorname{then} T\left(i.\operatorname{val}\right) + \left((a\left(i.\operatorname{val}\right): \mathbb{Q}) - 1\right) \cdot \operatorname{c}\left(i.\operatorname{val}\right) \operatorname{else} (a\left(j.\operatorname{val}\right): \mathbb{Q}) \cdot \operatorname{r}\left(\operatorname{max}\left(i.\operatorname{val}, j.\operatorname{val}\right)\right))\right)$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/MandalMannaDQQuotientDeterminant.quotient` (`✓ std3`).

*Citation.* Santanu Mandal and Pallabi Manna (2026). *The Distance Laplacian and Distance Signless Laplacian Spectra of C-Graphs*. DOI: [10.48550/arXiv.2610.08599](https://doi.org/10.48550/arXiv.2610.08599). URL: <https://arxiv.org/abs/2610.08599v1>.

*Commentary.*

Theorem 4.3 gives these entries. The factor on an off-diagonal entry is the size of its column block.

**Definition 1.6 (Column-normalized diagonal).**

$$\forall a: \mathbb{N} \to \mathbb{N}, \forall T: \mathbb{N} \to \mathbb{Q}, \forall i: \mathbb{N}, \operatorname{normalizedDiagonal}\left(a, T, i\right) = \left(\operatorname{X} - \operatorname{C}\left(T\left(i\right)\right) + \operatorname{C}\left(\operatorname{c}\left(i\right)\right)\right) \cdot \operatorname{C}\left((a\left(i\right): \mathbb{Q})^{-1}\right) - \operatorname{C}\left(\operatorname{c}\left(i\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/MandalMannaDQQuotientDeterminant.normalizedDiagonal` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Inverse is the total rational inverse. The determinant identity applies it only at positive block sizes.

**Definition 1.7 (Column-normalized symmetric matrix).**

$$\forall R: \operatorname{Type}, [\operatorname{CommRing}\left(R\right)] \forall n: \mathbb{N}, \forall b: \mathbb{N} \to R, \forall r: \mathbb{N} \to R, \forall i: \operatorname{Fin}\left(n\right), \forall j: \operatorname{Fin}\left(n\right), \operatorname{dense}\left(n, b, r, i, j\right) = (\operatorname{if} i = j \operatorname{then} b\left(i.\operatorname{val}\right) \operatorname{else} -r\left(\operatorname{max}\left(i.\operatorname{val}, j.\operatorname{val}\right)\right))$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/MandalMannaDQQuotientDeterminant.dense` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Santanu Mandal and Pallabi Manna (2026). *The Distance Laplacian and Distance Signless Laplacian Spectra of C-Graphs*. DOI: [10.48550/arXiv.2610.08599](https://doi.org/10.48550/arXiv.2610.08599). URL: <https://arxiv.org/abs/2610.08599v1>.

*Commentary.*

The diagonal is b(i). Each off-diagonal entry is minus the later-index weight.

**Definition 1.8 (Diagonal after adjacent differences).**

$$\forall R: \operatorname{Type}, [\operatorname{CommRing}\left(R\right)] \forall n: \mathbb{N}, \forall b: \mathbb{N} \to R, \forall r: \mathbb{N} \to R, \forall i: \mathbb{N}, \operatorname{diagonalWeight}\left(n, b, r, i\right) = (\operatorname{if} i + 1 < n \operatorname{then} b\left(i\right) + b\left(i + 1\right) + 2 \cdot r\left(i + 1\right) \operatorname{else} b\left(i\right))$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/MandalMannaDQQuotientDeterminant.diagonalWeight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The last diagonal is b at the last vertex.

**Definition 1.9 (Entry on a path edge).**

$$\forall R: \operatorname{Type}, [\operatorname{CommRing}\left(R\right)] \forall b: \mathbb{N} \to R, \forall r: \mathbb{N} \to R, \forall i: \mathbb{N}, \operatorname{edgeWeight}\left(b, r, i\right) = -b\left(i + 1\right) - r\left(i + 1\right)$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/MandalMannaDQQuotientDeterminant.edgeWeight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

This is the symmetric off-diagonal entry between chronological vertices i and i + 1.

**Definition 1.10 (Admissible edge bits).**

$$\forall n: \mathbb{N}, \forall w: \operatorname{Fin}\left(n\right) \to \operatorname{Bool}, \operatorname{pathMatching}\left(w\right) \Leftrightarrow \left((\forall i: \operatorname{Fin}\left(n\right), (i.\operatorname{val} + 1 = n) \Rightarrow w\left(i\right) = \operatorname{false}) \land (\forall i: \operatorname{Fin}\left(n\right), \forall j: \operatorname{Fin}\left(n\right), (i.\operatorname{val} + 1 = j.\operatorname{val}) \Rightarrow (w\left(i\right) = \operatorname{false} \lor w\left(j\right) = \operatorname{false}))\right)$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/MandalMannaDQQuotientDeterminant.pathMatching` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Bit i selects the edge from reverse vertex i to reverse vertex i + 1. The last bit is false and consecutive true bits would share a vertex.

**Definition 1.11 (Weight of an edge-bit word).**

$$\forall R: \operatorname{Type}, [\operatorname{CommRing}\left(R\right)] \forall n: \mathbb{N}, \forall d: \mathbb{N} \to R, \forall s: \mathbb{N} \to R, \forall w: \operatorname{Fin}\left(n\right) \to \operatorname{Bool}, \operatorname{matchingWeight}\left(d, s, w\right) = (\prod_{i: \operatorname{Fin}\left(n\right), w\left(i\right) = \operatorname{true}} (-s\left(n - 2 - i.\operatorname{val}\right)^{2})) \cdot (\prod_{i: \operatorname{Fin}\left(n\right), (w\left(i\right) = \operatorname{false}) \land (\operatorname{previousBit}\left(\operatorname{false}, w, i\right) = \operatorname{false})} d\left(n - 1 - i.\operatorname{val}\right))$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/MandalMannaDQQuotientDeterminant.matchingWeight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Previous is false at reverse index zero and otherwise is the bit at the preceding reverse index. Index subtraction is on natural numbers. An admissible word has one factor per chosen edge and one per uncovered vertex.

**Definition 1.12 (Sum over path matchings).**

$$\forall R: \operatorname{Type}, [\operatorname{CommRing}\left(R\right)] \forall n: \mathbb{N}, \forall d: \mathbb{N} \to R, \forall s: \mathbb{N} \to R, \operatorname{matchingSum}\left(n, d, s\right) = \sum_{w: \operatorname{Fin}\left(n\right) \to \operatorname{Bool}, \operatorname{pathMatching}\left(w\right)} \operatorname{matchingWeight}\left(d, s, w\right)$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/MandalMannaDQQuotientDeterminant.matchingSum` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each matching is counted once. An empty product is one.

**Definition 1.13 (Continuant on chronological prefixes).**

$$\forall R: \operatorname{Type}, [\operatorname{CommRing}\left(R\right)] \forall d: \mathbb{N} \to R, \forall s: \mathbb{N} \to R, \begin{aligned}\operatorname{continuant}\left(d, s, 0\right) = 1\\\operatorname{continuant}\left(d, s, 1\right) = d\left(0\right)\\\forall i: \mathbb{N}, \operatorname{continuant}\left(d, s, i + 2\right) = d\left(i + 1\right) \cdot \operatorname{continuant}\left(d, s, i + 1\right) - s\left(i\right)^{2} \cdot \operatorname{continuant}\left(d, s, i\right)\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/MandalMannaDQQuotientDeterminant.continuant` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The weights are fixed when passing to shorter prefixes.

**Theorem 1.14 (Adjacent differences preserve the determinant).**

$$\forall R: \operatorname{Type}, [\operatorname{CommRing}\left(R\right)] \forall n: \mathbb{N}, \forall b: \mathbb{N} \to R, \forall r: \mathbb{N} \to R, \operatorname{det}\left(\operatorname{dense}\left(n, b, r\right)\right) = \operatorname{det}\left(\operatorname{tridiagonal}\left(n, \operatorname{diagonalWeight}\left(n, b, r\right), \operatorname{edgeWeight}\left(b, r\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/MandalMannaDQQuotientDeterminant.dense_det_eq_tridiagonal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Taking the adjacent row differences and the corresponding column differences gives the tridiagonal matrix with diagonalWeight and edgeWeight. Each difference matrix has determinant one.

**Theorem 1.15 (Tridiagonal determinant as a matching sum).**

$$\forall R: \operatorname{Type}, [\operatorname{CommRing}\left(R\right)] \forall n: \mathbb{N}, \forall d: \mathbb{N} \to R, \forall s: \mathbb{N} \to R, \operatorname{det}\left(\operatorname{tridiagonal}\left(n, d, s\right)\right) = \operatorname{matchingSum}\left(n, d, s\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/MandalMannaDQQuotientDeterminant.tridiagonal_det_eq_matchingSum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any commutative ring, expand along the last vertex. Its unmatched and matched cases give the weighted path-matching sum, including empty and singleton paths.

**Theorem 1.16 (Matching sum as a continuant).**

$$\forall R: \operatorname{Type}, [\operatorname{CommRing}\left(R\right)] \forall n: \mathbb{N}, \forall d: \mathbb{N} \to R, \forall s: \mathbb{N} \to R, \operatorname{matchingSum}\left(n, d, s\right) = \operatorname{continuant}\left(d, s, n\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/MandalMannaDQQuotientDeterminant.matchingSum_eq_continuant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With both weight sequences fixed, the matching sum has the same initial values and two-step recurrence as the continuant.

**Theorem 1.17 (Expansion for arbitrary rational transmissions).**

$$\forall n: \mathbb{N}, \forall a: \mathbb{N} \to \mathbb{N}, \forall T: \mathbb{N} \to \mathbb{Q}, (\forall i: \mathbb{N}, (i < n) \Rightarrow 0 < a\left(i\right)) \Rightarrow \operatorname{let} b := \operatorname{normalizedDiagonal}\left(a, T\right) \operatorname{in} \operatorname{let} d := \operatorname{diagonalWeight}\left(n, b, \lambda i: \mathbb{N}\mapsto \operatorname{C}\left(\operatorname{r}\left(i\right)\right)\right) \operatorname{in} \operatorname{let} s := \operatorname{edgeWeight}\left(b, \lambda i: \mathbb{N}\mapsto \operatorname{C}\left(\operatorname{r}\left(i\right)\right)\right) \operatorname{in} (\operatorname{det}\left(\operatorname{X} \cdot \operatorname{I} - \operatorname{quotient}\left(n, a, T\right)\right) = (\prod_{i: \operatorname{Fin}\left(n\right)} \operatorname{C}\left((a\left(i.\operatorname{val}\right): \mathbb{Q})\right)) \cdot \operatorname{matchingSum}\left(n, d, s\right)) \land (\operatorname{matchingSum}\left(n, d, s\right) = \operatorname{continuant}\left(d, s, n\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/MandalMannaDQQuotientDeterminant.quotient_det_matching` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Santanu Mandal and Pallabi Manna (2026). *The Distance Laplacian and Distance Signless Laplacian Spectra of C-Graphs*. DOI: [10.48550/arXiv.2610.08599](https://doi.org/10.48550/arXiv.2610.08599). URL: <https://arxiv.org/abs/2610.08599v1>.

*Commentary.*

The identity is in the polynomial ring over the rationals. Here X is its indeterminate, C embeds a rational as a constant polynomial, and I is the identity matrix. Column scaling makes the matrix symmetric with off-diagonal entry minus the distance at the later index. Subtract each next row from its predecessor and perform the corresponding column differences, leaving the last row and column unchanged. Both operations have determinant one and yield the stated diagonal and edge weights.

Expanding the tridiagonal determinant gives the continuant step. A path matching either leaves the final vertex uncovered or joins it to its predecessor. Those disjoint cases give the same step and the same empty and singleton values.

**Theorem 1.18 (Expansion for the connected C-graph quotient).**

$$\forall n: \mathbb{N}, (2 \leq n) \Rightarrow \left((\operatorname{Even}\left(n\right)) \Rightarrow \forall a: \operatorname{Fin}\left(n\right) \to \mathbb{N}, (\forall i: \operatorname{Fin}\left(n\right), 0 < a\left(i\right)) \Rightarrow \operatorname{let} A := \operatorname{blockSizes}\left(a\right) \operatorname{in} \operatorname{let} T := \operatorname{transmission}\left(n, A\right) \operatorname{in} \operatorname{let} b := \operatorname{normalizedDiagonal}\left(A, T\right) \operatorname{in} \operatorname{let} d := \operatorname{diagonalWeight}\left(n, b, \lambda i: \mathbb{N}\mapsto \operatorname{C}\left(\operatorname{r}\left(i\right)\right)\right) \operatorname{in} \operatorname{let} s := \operatorname{edgeWeight}\left(b, \lambda i: \mathbb{N}\mapsto \operatorname{C}\left(\operatorname{r}\left(i\right)\right)\right) \operatorname{in} (\operatorname{det}\left(\operatorname{X} \cdot \operatorname{I} - \operatorname{quotient}\left(n, A, T\right)\right) = (\prod_{i: \operatorname{Fin}\left(n\right)} \operatorname{C}\left((a\left(i\right): \mathbb{Q})\right)) \cdot \operatorname{matchingSum}\left(n, d, s\right)) \land (\operatorname{matchingSum}\left(n, d, s\right) = \operatorname{continuant}\left(d, s, n\right))\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/MandalMannaDQQuotientDeterminant.result` (`✓ std3`). ∎

*Resolves.* `Problems/mandal-manna-dq-quotient-determinant` (proved) by `D5/S3/Combinatorics/SpectralGraph/MandalMannaDQQuotientDeterminant.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"mandal-manna-dq-quotient-determinant","declaration_gid":"D5/S3/Combinatorics/SpectralGraph/MandalMannaDQQuotientDeterminant.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Pallabi Manna; Santanu Mandal; Fernando C. Tura (2026). *The Spectral Theory of Cographs: A Survey, Organized by Graph Matrix*. URL: <https://arxiv.org/html/2611.06981v1#S14.Thmtheorem6>.

*Commentary.*

Open Problem 14.6 asks for a closed form for the distance signless Laplacian quotient determinant. For even order at least two, use the positive chronological block sizes and their actual transmissions. The product of the block sizes scales the weighted path-matching sum, and that sum is also the continuant.

## References

- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/MandalMannaDQQuotientDeterminant.blockSizes`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/MandalMannaDQQuotientDeterminant.c`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/MandalMannaDQQuotientDeterminant.continuant`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/MandalMannaDQQuotientDeterminant.dense`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/MandalMannaDQQuotientDeterminant.dense_det_eq_tridiagonal`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/MandalMannaDQQuotientDeterminant.diagonalWeight`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/MandalMannaDQQuotientDeterminant.edgeWeight`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/MandalMannaDQQuotientDeterminant.matchingSum`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/MandalMannaDQQuotientDeterminant.matchingSum_eq_continuant`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/MandalMannaDQQuotientDeterminant.matchingWeight`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/MandalMannaDQQuotientDeterminant.normalizedDiagonal`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/MandalMannaDQQuotientDeterminant.pathMatching`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/MandalMannaDQQuotientDeterminant.quotient`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/MandalMannaDQQuotientDeterminant.quotient_det_matching`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/MandalMannaDQQuotientDeterminant.r`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/MandalMannaDQQuotientDeterminant.result`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/MandalMannaDQQuotientDeterminant.transmission`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/MandalMannaDQQuotientDeterminant.tridiagonal_det_eq_matchingSum`
- Dependency: [D5/S3/Quantum/FockSpace/ForbiddenNeighbourDeterminant](../../Quantum/FockSpace/ForbiddenNeighbourDeterminant.md)
