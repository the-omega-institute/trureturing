# The Exact Circular 1432 Count

## Abstract

Counting binary words gives the circular 1432 enumeration for every positive size and decreasing pattern length.

**Theorem 1.1 (Closed form for all positive sizes and pattern lengths).**

$$\forall n, k \in \mathbb{N}, 1 \leq n \land 1 \leq k \implies a\left(n, k\right) = \begin{cases}0&k = 1\\1&k = 2 \land n = 1\\0&k = 2 \land 2 \leq n\\1 + \left\lfloor\frac{(n - 2)^{2} + 1}{2}\right\rfloor&k = 3\\1&k = 4 \land n \leq 2\\2^{n - 1} - \left\lfloor\frac{3(n - 2) + 1}{2}\right\rfloor&k = 4 \land 3 \leq n\\2^{n} + 1 - (2n + C\left(n, 3\right))&5 \leq k\end{cases}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherSideCardinalityTransfer.wishpool_target` (`✓ std3`). ∎

*Resolves.* `Problems/archer-circular-1432` (proved) by `D5/S3/Combinatorics/RotationAvoidance/ArcherSideCardinalityTransfer.wishpool_target`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"archer-circular-1432","declaration_gid":"D5/S3/Combinatorics/RotationAvoidance/ArcherSideCardinalityTransfer.wishpool_target","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

In the Section 4 enumeration question of Archer, Borsh, Bridges, Graves and Jeske, a(n, k) counts single-cycle permutations on n labels whose one-line notation has no strictly decreasing subsequence of length k and whose cycle word avoids 1432 from every starting label. An occurrence of 1432 has ranks 1, 4, 3, 2 at four increasing positions. Each qualifying permutation contributes once.

Every subtraction is natural-number subtraction, truncated at zero. Floor signs give natural-number division by two. C(n, 3) is the binomial coefficient and is zero for n below three.

After setting aside the increasing rooted word, the position and value encodings count the words whose successor permutations avoid decreasing triples when k = 3. For k = 4 both encodings identify failures with binary words that start with 0, end with 1, and have an internal run of length at least two. Inclusion-exclusion accounts for the shared words in each pair of classes.

## References

- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherSideCardinalityTransfer.wishpool_target`
- Dependency: [D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryPositionGrammar](ArcherBinaryPositionGrammar.md)
- Dependency: [D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryRunCounts](ArcherBinaryRunCounts.md)
- Dependency: [D5/S3/Combinatorics/RotationAvoidance/ArcherBinarySideEncoding](ArcherBinarySideEncoding.md)
- Dependency: [D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryValueGrammar](ArcherBinaryValueGrammar.md)
- Dependency: [D5/S3/Combinatorics/RotationAvoidance/ArcherCountAssembly](ArcherCountAssembly.md)
- Dependency: [D5/S3/Combinatorics/RotationAvoidance/ArcherValueBinaryCutoffs](ArcherValueBinaryCutoffs.md)
