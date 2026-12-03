# Schmidt–Tura Problem 8.2

## Abstract

Minimal signatures for at least two positive distance eigenvalues at two, three and four levels.

**Definition 1.1 (Graph of a signature).**

Lean statement: `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem82.signatureGraph`

*Formalization.* `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem82.signatureGraph` (`✓ std3`).

*Citation.* Dionatan R. Schmidt and Fernando C. Tura (2026). *The inertia of the distance matrix of threshold graphs*. DOI: [10.48550/arXiv.2612.02794](https://doi.org/10.48550/arXiv.2612.02794). URL: <https://arxiv.org/abs/2612.02794v1>.

*Commentary.*

Read the coordinates in the order t₁, s₁, …, tₕ, sₕ. The vertices of cell i are indexed by the natural numbers below the ith size. Distinct vertices are adjacent exactly when the larger of their zero-based cell indices is odd. This is the creation word with alternating isolated and dominating runs. With all sizes positive, the last run joins every earlier vertex, so every graph distance is finite.

**Definition 1.2 (Qualifying signatures).**

Lean statement: `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem82.Qualifies`

*Formalization.* `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem82.Qualifies` (`✓ std3`).

*Citation.* Dionatan R. Schmidt and Fernando C. Tura (2026). *The inertia of the distance matrix of threshold graphs*. DOI: [10.48550/arXiv.2612.02794](https://doi.org/10.48550/arXiv.2612.02794). URL: <https://arxiv.org/abs/2612.02794v1>.

*Commentary.*

All coordinates are strictly positive. The real shortest-path distance matrix has at least two strictly positive eigenvalues, counted with their multiplicities. Minimality uses the coordinatewise order on signatures.

At two levels, the frozen theorem `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraThresholdInertia.two_positive_iff_listed` characterizes qualification by domination of the fifteen patterns of Conjecture 8.3. These patterns are all positive and pairwise incomparable in the coordinatewise order. Every qualifying signature dominates a listed pattern, which itself qualifies by the reverse implication. Thus a minimal qualifying signature equals that pattern. Conversely, if a qualifying signature lies below a listed pattern, it dominates another listed pattern. Incomparability forces the two patterns to coincide, and antisymmetry forces equality with the intermediate signature. The fifteen patterns are therefore exactly the minimal qualifying signatures at two levels.

**Definition 1.3 (Three-level list).**

Lean statement: `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem82.threeLevelMinima`

*Formalization.* `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem82.threeLevelMinima` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Dionatan R. Schmidt and Fernando C. Tura (2026). *The inertia of the distance matrix of threshold graphs*. DOI: [10.48550/arXiv.2612.02794](https://doi.org/10.48550/arXiv.2612.02794). URL: <https://arxiv.org/abs/2612.02794v1>.

*Commentary.*

Read the first component of each entry of level3Generators as a six-coordinate signature. The second component supplies the integral congruence certificate.

**Definition 1.4 (Four-level list).**

Lean statement: `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem82.fourLevelMinima`

*Formalization.* `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem82.fourLevelMinima` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Dionatan R. Schmidt and Fernando C. Tura (2026). *The inertia of the distance matrix of threshold graphs*. DOI: [10.48550/arXiv.2612.02794](https://doi.org/10.48550/arXiv.2612.02794). URL: <https://arxiv.org/abs/2612.02794v1>.

*Commentary.*

Read the first component of each entry of level4Generators as an eight-coordinate signature. The second component supplies the integral congruence certificate.

**Theorem 1.5 (Three levels).**

$$\operatorname{length}(M)=47 \land (\forall x \in \mathbb{N}^{6}, \operatorname{MinimalQualifies}(x)\iff x \in M) \land (\forall x \in \mathbb{N}^{6}, (\forall i, 0<x_{i}) \Rightarrow (i_{+}(D(G_{x}))\geq 2 \iff \exists r \in M, r\leq x))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem82.problem82_three_levels` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Dionatan R. Schmidt and Fernando C. Tura (2026). *The inertia of the distance matrix of threshold graphs*. DOI: [10.48550/arXiv.2612.02794](https://doi.org/10.48550/arXiv.2612.02794). URL: <https://arxiv.org/abs/2612.02794v1>.

*Commentary.*

There are 47 entries in the list M. For any six-coordinate natural signature, minimality for the qualifying predicate is equivalent to membership in M. For any strictly positive signature, qualification is equivalent to dominating one of those entries. The checker verifies 26 boxes covering the complement.

**Theorem 1.6 (Four levels).**

$$\operatorname{length}(M)=76 \land (\forall x \in \mathbb{N}^{8}, \operatorname{MinimalQualifies}(x)\iff x \in M) \land (\forall x \in \mathbb{N}^{8}, (\forall i, 0<x_{i}) \Rightarrow (i_{+}(D(G_{x}))\geq 2 \iff \exists r \in M, r\leq x))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem82.problem82_four_levels` (`✓ std3`). ∎

*Resolves.* `Problems/schmidt-tura-2026-problem-82` (proved) by `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem82.problem82_four_levels` and `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem82.problem82_three_levels` and `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraThresholdInertia.two_positive_iff_listed`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"schmidt-tura-2026-problem-82","declaration_gid":"D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem82.problem82_four_levels","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"schmidt-tura-2026-problem-82","declaration_gid":"D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem82.problem82_three_levels","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"schmidt-tura-2026-problem-82","declaration_gid":"D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraThresholdInertia.two_positive_iff_listed","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Dionatan R. Schmidt and Fernando C. Tura (2026). *The inertia of the distance matrix of threshold graphs*. DOI: [10.48550/arXiv.2612.02794](https://doi.org/10.48550/arXiv.2612.02794). URL: <https://arxiv.org/abs/2612.02794v1>.

*Commentary.*

There are 76 entries in the list M. For any eight-coordinate natural signature, minimality for the qualifying predicate is equivalent to membership in M. For any strictly positive signature, qualification is equivalent to dominating one of those entries. The checker verifies 46 boxes covering the complement.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem82.Qualifies`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem82.fourLevelMinima`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem82.problem82_four_levels`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem82.problem82_three_levels`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem82.signatureGraph`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem82.threeLevelMinima`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraThresholdInertia.two_positive_iff_listed`
- Dependency: [D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraSignatureCertificates](SchmidtTuraSignatureCertificates.md)
