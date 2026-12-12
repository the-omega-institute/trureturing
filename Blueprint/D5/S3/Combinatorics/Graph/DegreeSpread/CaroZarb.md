# Minimum degree spreads and their common limit

## Abstract

Uniform additive degree spread comparison and common normalized limits.

**Definition 1.1 (Inclusive degree windows).**

$$\operatorname{degreeWindow}\left(G, k, a\right) = \{v \in V \mid a \le \operatorname{deg}\left(G, v\right) \le a + k\}$$

*Formalization.* `D5/S3/Combinatorics/Graph/DegreeSpread/CaroZarb.degreeWindow` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yair Caro and Christina Zarb (2026). *Spreads of degrees in maximal d-degenerate graphs*. DOI: [10.48550/arXiv.2612.16300](https://doi.org/10.48550/arXiv.2612.16300). URL: <https://arxiv.org/abs/2612.16300v1>.

*Commentary.*

For a simple graph on a finite vertex type V, a and k are natural numbers. A window counts vertices with degrees between a and a + k, including both endpoints and all repeated degrees.

**Definition 1.2 (Maximum window count).**

$$\operatorname{degreeSpread}\left(G, k\right) = \max_{0 \le a \le \left|V\right|} \left|\operatorname{degreeWindow}\left(G, k, a\right)\right|$$

*Formalization.* `D5/S3/Combinatorics/Graph/DegreeSpread/CaroZarb.degreeSpread` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yair Caro and Christina Zarb (2026). *Spreads of degrees in maximal d-degenerate graphs*. DOI: [10.48550/arXiv.2612.16300](https://doi.org/10.48550/arXiv.2612.16300). URL: <https://arxiv.org/abs/2612.16300v1>.

*Commentary.*

The maximum ranges over integer starts. All degrees are strictly below the vertex count, so larger starts have empty windows. A nonempty set of vertices with degree range at most k fits in the window that starts at its minimum degree. For k = 0 the spread is the largest multiplicity of a single degree.

**Definition 1.3 (Minimum over edge-maximal d-degenerate graphs).**

$$\operatorname{MD}\left(n, d, k\right) = \operatorname{inf} \{\operatorname{degreeSpread}\left(G, k\right) \mid G \in \operatorname{SimpleGraph}\left(\operatorname{Fin}\left(n\right)\right), \operatorname{IsMaximalDegenerate}\left(G, d\right)\}$$

*Formalization.* `D5/S3/Combinatorics/Graph/DegreeSpread/CaroZarb.MD` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yair Caro and Christina Zarb (2026). *Spreads of degrees in maximal d-degenerate graphs*. DOI: [10.48550/arXiv.2612.16300](https://doi.org/10.48550/arXiv.2612.16300). URL: <https://arxiv.org/abs/2612.16300v1>.

*Commentary.*

CaroZarb.MD is the natural infimum of the attainable spreads. When d is at most n, the class is nonempty and the infimum is attained.

**Definition 1.4 (Minimum over d-trees).**

$$\operatorname{MT}\left(n, d, k\right) = \operatorname{inf} \{\operatorname{degreeSpread}\left(G, k\right) \mid G \in \operatorname{SimpleGraph}\left(\operatorname{Fin}\left(n\right)\right), \operatorname{IsDTree}\left(G, d\right)\}$$

*Formalization.* `D5/S3/Combinatorics/Graph/DegreeSpread/CaroZarb.MT` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yair Caro and Christina Zarb (2026). *Spreads of degrees in maximal d-degenerate graphs*. DOI: [10.48550/arXiv.2612.16300](https://doi.org/10.48550/arXiv.2612.16300). URL: <https://arxiv.org/abs/2612.16300v1>.

*Commentary.*

CaroZarb.MT is the natural infimum of the attainable spreads. When d is at most n, a schedule that retires each arrival at its own step supplies a d-tree, and the infimum is attained.

**Theorem 1.5 (Comparison by graph-class inclusion).**

$$\forall n \in \mathbb{N}, d \in \mathbb{N}, k \in \mathbb{N},\; d \le n \Rightarrow \operatorname{MD}\left(n, d, k\right) \le \operatorname{MT}\left(n, d, k\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/DegreeSpread/CaroZarb.md_le_mt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yair Caro and Christina Zarb (2026). *Spreads of degrees in maximal d-degenerate graphs*. DOI: [10.48550/arXiv.2612.16300](https://doi.org/10.48550/arXiv.2612.16300). URL: <https://arxiv.org/abs/2612.16300v1>.

*Commentary.*

Every d-tree is edge-maximal d-degenerate. Apply that inclusion to a d-tree attaining MT. This is the lower comparison used in the limit proof.

**Theorem 1.6 (Uniform additive upper bound).**

$$\forall n \in \mathbb{N}, d \in \mathbb{N}, k \in \mathbb{N},\; \operatorname{MT}\left(n, d, k\right) \le \operatorname{MD}\left(n, d, k\right) + (2 \cdot d - 1)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/DegreeSpread/CaroZarb.mt_le_md_add` (`✓ std3`). ∎

*Resolves.* `Problems/caro-zarb-2026-uniform-additive-conjecture` (proved) by `D5/S3/Combinatorics/Graph/DegreeSpread/CaroZarb.mt_le_md_add`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"caro-zarb-2026-uniform-additive-conjecture","declaration_gid":"D5/S3/Combinatorics/Graph/DegreeSpread/CaroZarb.mt_le_md_add","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Yair Caro and Christina Zarb (2026). *Spreads of degrees in maximal d-degenerate graphs*. DOI: [10.48550/arXiv.2612.16300](https://doi.org/10.48550/arXiv.2612.16300). URL: <https://arxiv.org/abs/2612.16300v1>.

*Commentary.*

For 0 < d < n, start with a maximal d-degenerate minimizer in a saturated order with d initial vertices and L = n − d arrivals. Use the arrival degree excesses above d as durations. Add the shortfall up to dL to the last original arrival, whose degree is d. The adjustment is positive because total degree excess is d(L − 1).

The cyclic ordering keeps the adjusted label last. Each unwrapped arrival matches its original degree, and the wrapped final arrival still has degree d. Only the d seeds and at most d − 1 other wrapped arrivals are unmatched. The same degree-preserving pairing works for every width and every window start.

For n < d the d-tree class is empty and its natural infimum is zero, so the upper bound follows from nonnegativity. At n = d the complete graph is the unique edge-maximal d-degenerate graph and is a d-tree. At d = 0 the edgeless graph is the unique member of both classes and both optima equal n. The subtraction in the bound is natural subtraction, so the additive term is zero at d = 0.

The conjecture immediately after Problem 35 asks for an absolute multiple of d bounding the gap for every positive d and natural k at all sufficiently large orders. The comparison gives constant 2 at every order n greater than d.

**Theorem 1.7 (Both normalized optima converge to a common real limit).**

$$\forall d \in \mathbb{N}, k \in \mathbb{N},\; \exists c \in \mathbb{R},\; \lim_{n\to\infty} \frac{\operatorname{MT}\left(n, d, k\right)}{n} = c \land \lim_{n\to\infty} \frac{\operatorname{MD}\left(n, d, k\right)}{n} = c$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/DegreeSpread/CaroZarb.exists_normalized_limits` (`✓ std3`). ∎

*Resolves.* `Problems/caro-zarb-2026-problem-35` (proved) by `D5/S3/Combinatorics/Graph/DegreeSpread/CaroZarb.exists_normalized_limits`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"caro-zarb-2026-problem-35","declaration_gid":"D5/S3/Combinatorics/Graph/DegreeSpread/CaroZarb.exists_normalized_limits","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Yair Caro and Christina Zarb (2026). *Spreads of degrees in maximal d-degenerate graphs*. DOI: [10.48550/arXiv.2612.16300](https://doi.org/10.48550/arXiv.2612.16300). URL: <https://arxiv.org/abs/2612.16300v1>.

*Commentary.*

For positive d, glue two minimizing d-trees along their initial d-clique and concatenate the attachment orders. Degrees off the shared clique are preserved. For each window, the shared clique contributes at most d vertices above the sum of the original counts.

With d and k fixed, add d to MT at order d + L for positive L and use zero at L = 0. The resulting nonnegative sequence is subadditive, so Fekete's lemma gives convergence after division by L. The factors L/(d + L) and d/(d + L) give the full-order normalization.

The separate theorems `D5/S3/Combinatorics/Graph/DegreeSpread/CaroZarb.md_le_mt` and `D5/S3/Combinatorics/Graph/DegreeSpread/CaroZarb.mt_le_md_add` give the squeeze at every shifted order d + L, including L = 0. Here n tends to infinity through the natural numbers and each quotient is real.

At d = 0 both optima equal n, so both quotients are 1 for n > 0. The common-limit theorem answers Problem 35 for every pair of parameters in its published range, with d positive and k natural.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/DegreeSpread/CaroZarb.MD`
- Truth anchor: `D5/S3/Combinatorics/Graph/DegreeSpread/CaroZarb.MT`
- Truth anchor: `D5/S3/Combinatorics/Graph/DegreeSpread/CaroZarb.degreeSpread`
- Truth anchor: `D5/S3/Combinatorics/Graph/DegreeSpread/CaroZarb.degreeWindow`
- Truth anchor: `D5/S3/Combinatorics/Graph/DegreeSpread/CaroZarb.exists_normalized_limits`
- Truth anchor: `D5/S3/Combinatorics/Graph/DegreeSpread/CaroZarb.md_le_mt`
- Truth anchor: `D5/S3/Combinatorics/Graph/DegreeSpread/CaroZarb.md_le_mt`
- Truth anchor: `D5/S3/Combinatorics/Graph/DegreeSpread/CaroZarb.mt_le_md_add`
- Truth anchor: `D5/S3/Combinatorics/Graph/DegreeSpread/CaroZarb.mt_le_md_add`
- Dependency: [D5/S3/Combinatorics/Graph/DegreeSpread/CliqueSchedule](CliqueSchedule.md)
- Dependency: [D5/S3/Combinatorics/Graph/DegreeSpread/GraphClasses](GraphClasses.md)
