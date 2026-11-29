# The closed Seidel interval for C-graphs

## Abstract

The closed Seidel interval for positive-block C-graphs.

**Definition 1.1 (Seidel matrix).**

Lean statement: `D5/S3/Combinatorics/SpectralGraph/Cographs/MannaMandalTuraSeidelGap.seidel`

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/Cographs/MannaMandalTuraSeidelGap.seidel` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Pallabi Manna; Santanu Mandal; Fernando C. Tura (2026). *The Spectral Theory of Cographs: A Survey, Organized by Graph Matrix*. URL: <https://arxiv.org/pdf/2611.06981v1#page=23>.

*Commentary.*

For a simple graph G on V, J has every entry equal to one. The real Seidel matrix is J − I − 2A(G), where A(G) is the adjacency matrix.

**Theorem 1.2 (Closed exclusion for both block parities).**

$$\forall a : List\left(\mathbb{N}\right), (\forall b \in a, 0 < b) \Rightarrow 2 \leq sum\left(a\right) \Rightarrow \forall x : \mathbb{R}, x \in spec\left(S\left(C\left(a\right)\right)\right) \Rightarrow -\sqrt{2} \leq x \Rightarrow x \leq \sqrt{2} \Rightarrow x = -1 \lor x = 1$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/Cographs/MannaMandalTuraSeidelGap.result` (`✓ std3`). ∎

*Resolves.* `Problems/manna-mandal-tura-2026-cograph-seidel-gap` (proved) by `D5/S3/Combinatorics/SpectralGraph/Cographs/MannaMandalTuraSeidelGap.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"manna-mandal-tura-2026-cograph-seidel-gap","declaration_gid":"D5/S3/Combinatorics/SpectralGraph/Cographs/MannaMandalTuraSeidelGap.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Pallabi Manna; Santanu Mandal; Fernando C. Tura (2026). *The Spectral Theory of Cographs: A Survey, Organized by Graph Matrix*. URL: <https://arxiv.org/pdf/2611.06981v1#page=23>.

*Commentary.*

Here C(a) starts with the edgeless graph on the first block. Each later step complements the disjoint union of the current graph and the clique on the next block. All sizes in the list are positive, and the sum counts the vertices. Both even and odd lists are included. At order one the Seidel spectrum consists of zero.

The matrix rows give two scalar updates per block pair. By using the partial sums on clique and independent blocks, one obtains a ratio that starts at one and would have to finish at minus one. For 0 ≤ μ < 1, the ratio after each full pair lies strictly between −1 and 0. Above one the positive invariant bound is the spectral parameter minus one. The negative branch stays a strictly greater distance from zero than the terminal empty block permits.

An odd list starts with an empty clique in the paired equations. For μ < 0, reverse the order of the pairs, swap their block sizes, and send (w, v) to (v, −w). The reversed transfer has parameter −μ, so the nonnegative bounds apply to its states. Reversal moves the leading empty clique to a trailing empty independent block. Both boundaries cover the edgeless or complete case with just one nonempty block.

**Theorem 1.3 (Both endpoints are sharp on even singleton lists).**

$$\forall \varepsilon : \mathbb{R}, 0 < \varepsilon \Rightarrow \exists k : \mathbb{N}, 2 \leq k \land (\exists x : \mathbb{R}, \sqrt{2} < x \land x < \sqrt{2} + \varepsilon \land x \in spec\left(S\left(C\left(replicate\left(2 \cdot k, 1\right)\right)\right)\right) \land -x \in spec\left(S\left(C\left(replicate\left(2 \cdot k, 1\right)\right)\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/Cographs/MannaMandalTuraSeidelGap.sharp` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Pallabi Manna; Santanu Mandal; Fernando C. Tura (2026). *The Spectral Theory of Cographs: A Survey, Organized by Graph Matrix*. URL: <https://arxiv.org/pdf/2611.06981v1#page=23>.

*Commentary.*

The all-singleton list with 2k blocks gives a fixed transfer matrix. It has determinant one and trace 2−4/(μ²−1). With θ = π − 2π/(2k−1), the candidate eigenvalue √(1 + cos(π/(2k−1))⁻²) makes the trace 2 cos θ. Starting from (1,1), the terminal sum is zero at step k by the cosine recurrence. The two coordinates reconstructed per step satisfy the actual Seidel row equations and yield a nonzero eigenvector.

Reversing the transfer gives the negative eigenvalue for the same list. The positive eigenvalues approach √2 from above. Thus any increase of either endpoint's absolute value brings a nontrivial eigenvalue into the interval.

## References

- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/Cographs/MannaMandalTuraSeidelGap.result`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/Cographs/MannaMandalTuraSeidelGap.seidel`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/Cographs/MannaMandalTuraSeidelGap.sharp`
- Dependency: [D5/S3/Combinatorics/SpectralGraph/Cographs/CographSeidelTransfer](CographSeidelTransfer.md)
- Dependency: [D5/S3/Combinatorics/SpectralGraph/MandalMannaDQDilworthRefutation](../MandalMannaDQDilworthRefutation.md)
