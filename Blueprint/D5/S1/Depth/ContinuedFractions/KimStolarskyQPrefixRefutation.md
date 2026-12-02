# The standalone Kim–Stolarsky Q prefix

## Abstract

For every index n=3t+2 with t a nonnegative integer, no real root of the odd Q expression has a negative with the printed four-digit continued-fraction prefix.

**Definition 1.1 (The printed eventual prefix).**

Lean statement: `D5/S1/Depth/ContinuedFractions/KimStolarskyQPrefixRefutation.claim`

*Formalization.* `D5/S1/Depth/ContinuedFractions/KimStolarskyQPrefixRefutation.claim` (`✓ std3`).

*Citation.* Seon-Hong Kim and Kenneth B. Stolarsky (2026). *A Balanced Three or More-term Generalization of Nicomachus' Identity*. DOI: [10.5281/zenodo.21678529](https://doi.org/10.5281/zenodo.21678529). URL: <https://math.colgate.edu/~integers/aa98/aa98.pdf>.

*Commentary.*

Integers 26, A98, Theorem 1 and Remark 3, and arXiv:2511.15133v1, Theorem 1 and Remark 4, specify the same third expression. Put m equal to 10 to the power 4n+2. The claim asks for a sequence of real roots tending to minus four and an integer threshold N at least one. For every n at or above N, the root is for x P_(m,o)(x) minus x squared plus x cubed, where the original sum for P_(m,o) includes both j=0 and j=m. The negative root is required to begin with 4, 75 times 10 to the power 4n, 3, and the ceiling of (6m+100)/35. The digits are floors of the successive complete quotients. The first three fractional parts must be nonzero.

**Theorem 1.2 (No eventual threshold for the printed Q prefix).**

Lean statement: `D5/S1/Depth/ContinuedFractions/KimStolarskyQPrefixRefutation.result`

*Proof.* Machine-checked in Lean as `D5/S1/Depth/ContinuedFractions/KimStolarskyQPrefixRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/kim-stolarsky-eventual-q-prefix-conjecture` (refuted) by `D5/S1/Depth/ContinuedFractions/KimStolarskyQPrefixRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"kim-stolarsky-eventual-q-prefix-conjecture","declaration_gid":"D5/S1/Depth/ContinuedFractions/KimStolarskyQPrefixRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Seon-Hong Kim and Kenneth B. Stolarsky (2026). *A Balanced Three or More-term Generalization of Nicomachus' Identity*. DOI: [10.5281/zenodo.21678529](https://doi.org/10.5281/zenodo.21678529). URL: <https://math.colgate.edu/~integers/aa98/aa98.pdf>.

*Commentary.*

At n=3t+2, the parameter is 25 modulo 35 and at least ten to the tenth power. Hence k=(6m+95)/35 is an integer, and the printed ceiling is k+1.

Write y for the negative of a candidate root with the printed prefix. Then y exceeds four. If w is the fourth complete quotient, reversing the first three steps expresses y as 4+(12w+4)/((9m+4)w+3m), a decreasing function of w. The fourth floor gives w at least k+1.

Expanding the original sum reduces the root condition at y to a quadratic equation. The quadratic increases on the ray starting at four. Its value at the rational endpoint obtained by setting w=k+1 is strictly negative. The fourth-floor bound puts the quadratic at y at or below that negative value, which rules out the printed four-digit prefix for every real Q root at these indices.

For each proposed threshold N, the index 3N+2 defeats the requirement that the negatives of Q roots have the printed prefix at every index from N onward. The earlier refutation of the conjunction uses the R expression.

## References

- Truth anchor: `D5/S1/Depth/ContinuedFractions/KimStolarskyQPrefixRefutation.claim`
- Truth anchor: `D5/S1/Depth/ContinuedFractions/KimStolarskyQPrefixRefutation.result`
- Dependency: [D5/S1/Depth/ContinuedFractions/KimStolarskyEventualPrefixRefutation](KimStolarskyEventualPrefixRefutation.md)
