# Fastest ordinary coverage and largest teams

## Abstract

An eight-vertex graph has a largest feasible team of three robots, but two robots cover it in six moves and three need seven. Both position rules give the same result.

**Definition 1.1 (The fastest-team claim).**

$$P\left(gp\right) \lor P\left(mv\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/GeneralPosition/ShallcrossProblem82.claim` (`✓ std3`).

*Citation.* E. Shallcross, J. Tuite, A. Evans, A. Krishnakumar, S. Boshar (2025). *Solution to some conjectures on mobile position problems*. DOI: [10.48550/arXiv.2507.16622](https://doi.org/10.48550/arXiv.2507.16622). URL: <https://arxiv.org/abs/2507.16622v1>.

*Commentary.*

Problem 8.2 asks “Is the fastest solution always attained by a configuration with the largest number of robots?” For a rule R, P(R) says that for every finite connected simple graph G and every largest feasible team size m, there is an ordinary covering run with m robots that takes at most as many moves as every covering run of every team size. The displayed disjunction asks whether either of the two rules has that property.

Under Definitions 2.1–2.3, a move takes one robot along an edge to a vacant vertex, preserving general position or mutual visibility. The visited set begins with the initial occupied vertices and accumulates all occupied vertices. A team size is feasible if some run of that size visits the whole graph. The initial configuration is free and a tie qualifies. Ordinary coverage requires a visit by some robot at each vertex. The completely mobile variant asks for each robot to visit every vertex and has its own timing question.

**Theorem 1.2 (Refutation under both position rules).**

$$\neg (P\left(gp\right) \lor P\left(mv\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/GeneralPosition/ShallcrossProblem82.result` (`✓ std3`). ∎

*Resolves.* `Problems/shallcross-et-al-2025-fastest-mobile-position-coverage` (refuted) by `D5/S3/Combinatorics/Graph/GeneralPosition/ShallcrossProblem82.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"shallcross-et-al-2025-fastest-mobile-position-coverage","declaration_gid":"D5/S3/Combinatorics/Graph/GeneralPosition/ShallcrossProblem82.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* E. Shallcross, J. Tuite, A. Evans, A. Krishnakumar, S. Boshar (2025). *Solution to some conjectures on mobile position problems*. DOI: [10.48550/arXiv.2507.16622](https://doi.org/10.48550/arXiv.2507.16622). URL: <https://arxiv.org/abs/2507.16622v1>.

*Commentary.*

The eight-vertex witness and cut-vertex argument are due to GPT Pro. The graph has edges ab, bc, ca, ax, xp, xy, yq, yr. Shortest paths are unique, so the same occupied sets satisfy both rules.

For legal moves of at least three robots, two properties are invariant: having at most one robot in the set {y, q, r}, and having exactly three robots with b and c occupied. A visit to y forces the first property. A visit to x with that property forces the second. Thus every covering team of size at least three has size three, and b and c stay occupied.

The third robot can start at any of a, x, p, y, q, r. A certified search propagates its position and a bit mask of all visited vertices. Legal successors include each newly occupied vertex in the mask. Deduplication compares both components. None of the states through six moves covers the graph. The route a → x → p → x → y → q → y → r covers it in seven moves with b and c fixed.

Two robots visit at most two vertices initially and at most one new vertex per move, so at least six moves are needed. Starting at b and q, move the first robot along b → c → a → x → p and then the second along q → y → r. This covers all eight vertices in six moves, so a largest team is strictly slower under each rule.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/GeneralPosition/ShallcrossProblem82.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/GeneralPosition/ShallcrossProblem82.result`
- Dependency: [D5/S3/Combinatorics/Graph/GeneralPosition/CylinderSevenTen](CylinderSevenTen.md)
- Dependency: [D5/S3/Combinatorics/Graph/MutualVisibility/Model](../MutualVisibility/Model.md)
