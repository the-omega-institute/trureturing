# A six-element counterexample to Mitrović’s Conjecture 5.3

## Abstract

Two disjoint dual forks refute Mitrović’s automorphism formula for compatibility fibers.

**Definition 1.1 (Automorphisms and the least compatibility fiber).**

Lean statement: `D5/S3/Combinatorics/Poset/MitrovicConjectureFiveThreeRefutation.claim`

*Formalization.* `D5/S3/Combinatorics/Poset/MitrovicConjectureFiveThreeRefutation.claim` (`✓ std3`).

*Citation.* Stefan Mitrović (2025). *Linear function of a poset*. DOI: [10.48550/arXiv.2504.20975](https://doi.org/10.48550/arXiv.2504.20975). URL: <https://arxiv.org/abs/2504.20975v1>.

*Commentary.*

Relabel a finite poset by the positions from zero to one less than its size. A listing is a bijection from these positions to the elements. Each composition corresponds to its set of internal cuts between consecutive positions. It is compatible with a listing when each consecutive block is a linear extension of the subposet induced by the elements of that block.

A compatibility fiber consists of all listings with the same family of compatible compositions. Conjecture 5.3 asserts that, for every finite poset, the number of order automorphisms equals the minimum of the sizes of these fibers.

**Theorem 1.2 (Two dual forks give four automorphisms and a smallest fiber of eight).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Poset/MitrovicConjectureFiveThreeRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/mitrovic-2025-conjecture-5-3` (refuted) by `D5/S3/Combinatorics/Poset/MitrovicConjectureFiveThreeRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"mitrovic-2025-conjecture-5-3","declaration_gid":"D5/S3/Combinatorics/Poset/MitrovicConjectureFiveThreeRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Stefan Mitrović (2025). *Linear function of a poset*. DOI: [10.48550/arXiv.2504.20975](https://doi.org/10.48550/arXiv.2504.20975). URL: <https://arxiv.org/abs/2504.20975v1>.

*Commentary.*

Take the poset on the labels 0 through 5 with strict comparisons 0 < 4, 0 < 5, 1 < 3 and 2 < 3. One component has a unique minimum and the other a unique maximum. The four automorphisms independently swap the two leaves of each component.

A block is a linear extension exactly when it contains no reversed comparison. Thus a cut set is compatible exactly when it separates the two positions of each reversed arrow. Over all cut sets, these tests give a Boolean list for each listing. Two listings have equal Boolean lists exactly when their compatible families agree.

Enumerating the permutations and counting equal Boolean lists gives at least eight listings in every fiber. The listing (4, 1, 2, 3, 0, 5) has exactly eight in its fiber, so the conjectured equality would identify four with eight.

## References

- Truth anchor: `D5/S3/Combinatorics/Poset/MitrovicConjectureFiveThreeRefutation.claim`
- Truth anchor: `D5/S3/Combinatorics/Poset/MitrovicConjectureFiveThreeRefutation.result`
- Dependency: [D5/S3/Combinatorics/Poset/MitrovicConjectureFiveOneRefutation](MitrovicConjectureFiveOneRefutation.md)
