# Davila’s claw-free damage conjecture

## Abstract

A fifteen-vertex claw-free graph has zombie damage fifteen and ordinary damage at most three.

**Theorem 1.1 (Counterexample to Davila’s Conjecture 22).**

Lean statement: `D5/S3/Combinatorics/Graph/CopsAndRobbers/DavilaClawFreeRefutation.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CopsAndRobbers/DavilaClawFreeRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/davila-2026-claw-free-damage-bound` (refuted) by `D5/S3/Combinatorics/Graph/CopsAndRobbers/DavilaClawFreeRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"davila-2026-claw-free-damage-bound","declaration_gid":"D5/S3/Combinatorics/Graph/CopsAndRobbers/DavilaClawFreeRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Randy Davila (2026). *The Zombie Damage Number of a Graph*. DOI: [10.48550/arXiv.2607.16382](https://doi.org/10.48550/arXiv.2607.16382). URL: <https://arxiv.org/abs/2607.16382>.

*Commentary.*

Conjecture 22 asserts that the zombie damage number is at most four times the ordinary damage number on every finite connected claw-free graph. The two games use the same payoff. A robber turn that follows a noncapturing pursuer turn scores its departure vertex, including when the robber passes. Each vertex scores at most once.

Use the cycle on the integers modulo fifteen and make 0, 4, 5, 9, 10 and 14 a clique. Every vertex outside the clique has degree two. Every vertex in the clique has at most one neighbor outside it, so no three neighbors of a vertex form an independent set. The Lean proof checks claw-freeness directly on the finite adjacency relation.

Against a zombie starting at c, the robber starts at c + 2 and advances one vertex along the cycle each round. Whenever the zombie and robber are at i and i + 2, respectively, they are at distance two and i + 1 is their unique common neighbor. The zombie must move to i + 1, so the robber survives and restores the two-step gap. Induction gives this play against every legal zombie strategy. The first fifteen completed rounds score all fifteen vertices.

The ordinary cop starts at 0, captures whenever possible, and otherwise passes. Every clique vertex is within capture range. Outside the clique, the robber can stay in the starting component or enter the clique and be captured on the next turn. Induction shows that all scored vertices are contained in one three-vertex component. Thus the proposed inequality would imply that fifteen is at most twelve.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CopsAndRobbers/DavilaClawFreeRefutation.result`
- Dependency: [D5/S3/Combinatorics/Graph/Chordal/DavilaDamageRefutation](../Chordal/DavilaDamageRefutation.md)
