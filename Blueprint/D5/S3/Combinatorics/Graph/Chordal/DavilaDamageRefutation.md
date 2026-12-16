# Davila’s chordal damage conjecture

## Abstract

A twelve-vertex chordal graph forces at least two damaged vertices with connected domination number three.

**Theorem 1.1 (A counterexample to Davila’s Conjecture 21).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/DavilaDamageRefutation.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/DavilaDamageRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/davila-2026-chordal-damage-bound` (refuted) by `D5/S3/Combinatorics/Graph/Chordal/DavilaDamageRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"davila-2026-chordal-damage-bound","declaration_gid":"D5/S3/Combinatorics/Graph/Chordal/DavilaDamageRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Randy Davila (2026). *The Zombie Damage Number of a Graph*. DOI: [10.48550/arXiv.2607.16382](https://doi.org/10.48550/arXiv.2607.16382). URL: <https://arxiv.org/abs/2607.16382>.

*Commentary.*

The conjecture asserts that every finite connected chordal graph has equal ordinary and zombie damage numbers and that the common value is at most the floor of half the connected domination number. A vertex scores when the robber completes a move from it after a noncapturing pursuer turn. A pass completes a move. The payoff counts distinct scored vertices over the play, and each damage number is the least uniform bound attainable by a legal pursuer strategy.

Begin with a triangle on a, b and c. For each cyclic edge uv, add x, y and z with edges ux, vx, uy, xy, vz and xz. This gives twelve vertices and twenty-one edges. Eliminate all y and z vertices, then all x vertices, then the triangle. The checked order gives chordality by SimpleGraph.IsPEO.isChordal. The triangle is a connected dominating set. The three closed neighborhoods of the y vertices are pairwise disjoint, so every dominating set has at least three vertices.

After the cop chooses a start, the robber chooses an x outside the cop’s closed neighborhood. The cop cannot end the first move at x. The only vertex in both closed neighborhoods of y and z is x, so at least one of y and z is outside the cop’s new closed neighborhood. The robber moves there and scores x. After the second noncapturing cop turn the robber passes and scores that second vertex. This strategy works against every legal ordinary cop strategy, so the ordinary damage number is at least two, while the proposed bound is one.

The proof settles the universal conjunction in §7, p. 12 of arXiv:2607.16382v1 through its upper bound. The standalone equality question in Problem 25 and exact damage values on the witness are outside the result.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/DavilaDamageRefutation.result`
- Dependency: [D5/S3/Combinatorics/Graph/Chordal/Characterization](Characterization.md)
