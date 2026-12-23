# The two-copy test for periodic snakes

## Abstract

Two copies of a nonempty four-direction move word on the square lattice certify its infinite repetition.

**Theorem 1.1 (Marikov’s §8(4) implication).**

Lean statement: `D5/S3/Combinatorics/Polyomino/MarikovPeriodicSnake.marikov_8_4`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polyomino/MarikovPeriodicSnake.marikov_8_4` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Andrey Marikov (2026). *The polyomino inclusion problem is undecidable*. DOI: [10.48550/arXiv.2612.24925](https://doi.org/10.48550/arXiv.2612.24925). URL: <https://arxiv.org/abs/2612.24925v1>.

*Commentary.*

Start at the origin and follow the unit east, north, west and south moves of a nonempty finite word Q. A snake trace has distinct vertices, side adjacency at consecutive steps and no side contact at nonconsecutive indices. Side adjacency is Manhattan distance one. Corner contacts are permitted. If QQ is a snake word, the infinite repetition of Q is a snake word.

Put n = |Q| and let d be the displacement after n moves. The fundamental block contains vertices with indices 0 through n−1. Its endpoint at index n belongs to the next block. The two-copy trace includes the vertex at index 2n. Distinctness gives nonzero displacement and disjointness of the fundamental block from its immediate translate.

The full lattice separation proof uses the least intersecting shift and a strip-crossing argument. On the rectangle of pairwise vertex differences, the increments of the discrete angle cancel on elementary squares. The boundary increments force an intersection with the intermediate translate. This gives disjointness at every positive shift.

A distant side contact would extend a walk in the fundamental block by one edge. The resulting walk has endpoints separated by a positive multiple of d, so it contains a pair at displacement d. This either violates immediate disjointness or, when one witness is the new endpoint, violates disjointness at a neighboring positive shift.

**Theorem 1.2 (Exact two-copy criterion).**

Lean statement: `D5/S3/Combinatorics/Polyomino/MarikovPeriodicSnake.marikov_8_4_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polyomino/MarikovPeriodicSnake.marikov_8_4_iff` (`✓ std3`). ∎

*Resolves.* `Problems/marikov-2026-periodic-snake-two-copies` (proved) by `D5/S3/Combinatorics/Polyomino/MarikovPeriodicSnake.marikov_8_4_iff`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"marikov-2026-periodic-snake-two-copies","declaration_gid":"D5/S3/Combinatorics/Polyomino/MarikovPeriodicSnake.marikov_8_4_iff","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Andrey Marikov (2026). *The polyomino inclusion problem is undecidable*. DOI: [10.48550/arXiv.2612.24925](https://doi.org/10.48550/arXiv.2612.24925). URL: <https://arxiv.org/abs/2612.24925v1>.

*Commentary.*

The infinite repetition is a snake if and only if its first two periods form a snake. The reverse implication restricts the infinite trace to indices 0 through 2n. The theorem quantifies over every nonempty period. A one-letter period gives a ray. The empty word gives a singleton finite trace and defines no infinite repetition.

## References

- Truth anchor: `D5/S3/Combinatorics/Polyomino/MarikovPeriodicSnake.marikov_8_4`
- Truth anchor: `D5/S3/Combinatorics/Polyomino/MarikovPeriodicSnake.marikov_8_4_iff`
