# Two-liminal burning on small hypercubes

## Abstract

With persistent ignition eligibility, the two-liminal burning time of the n-cube is n in dimensions two through six.

**Definition 1.1 (Winning within a given horizon).**

Lean statement: `D5/S3/Combinatorics/Graph/Hypercube/LiminalBurning.Wins`

*Formalization.* `D5/S3/Combinatorics/Graph/Hypercube/LiminalBurning.Wins` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Anthony Bonato, Trent G. Marbach, John Marcoux, and Teddy Mishura (2025). *Between Burning and Cooling: Liminal Burning on Graphs*. DOI: [10.1016/j.disc.2026.115198](https://doi.org/10.1016/j.disc.2026.115198). URL: <https://arxiv.org/pdf/2505.10727v1>.

*Commentary.*

A vertex is a set of coordinates and neighbors differ in one coordinate. In each round, fire first spreads from previously burned vertices to their neighbors. If the board is unfinished, the Saboteur reveals two unburned, previously unrevealed vertices or all such vertices when fewer than two remain. The Arsonist can ignite any unburned vertex revealed by that point, including one from an earlier round. The winning predicate requires a legal winning reply to every legal reveal.

**Definition 1.2 (Least winning horizon).**

Lean statement: `D5/S3/Combinatorics/Graph/Hypercube/LiminalBurning.burningTime`

*Formalization.* `D5/S3/Combinatorics/Graph/Hypercube/LiminalBurning.burningTime` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Anthony Bonato, Trent G. Marbach, John Marcoux, and Teddy Mishura (2025). *Between Burning and Cooling: Liminal Burning on Graphs*. DOI: [10.1016/j.disc.2026.115198](https://doi.org/10.1016/j.disc.2026.115198). URL: <https://arxiv.org/pdf/2505.10727v1>.

*Commentary.*

Take the infimum of winning horizons from the empty burned and revealed sets. The winning set is nonempty in the dimensions of the theorem.

**Theorem 1.3 (Exact time with persistent eligibility).**

Lean statement: `D5/S3/Combinatorics/Graph/Hypercube/LiminalBurning.burning_time_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Hypercube/LiminalBurning.burning_time_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Anthony Bonato, Trent G. Marbach, John Marcoux, and Teddy Mishura (2025). *Between Burning and Cooling: Liminal Burning on Graphs*. DOI: [10.1016/j.disc.2026.115198](https://doi.org/10.1016/j.disc.2026.115198). URL: <https://arxiv.org/pdf/2505.10727v1>.

*Commentary.*

For every integer n with 2 ≤ n ≤ 6, the least winning horizon equals n. By the spread phase of round n, the first source reaches every vertex except its antipode. If the antipode is still unburned, it is eligible by the ignition phase, either from a past reveal or because it is the only fresh vertex.

For the lower bound, the Saboteur supplies a pair each round. At each branch every older revealed vertex has burned by propagation, so the reply must be one of the two offered vertices. At depth n − 1, each branch has a survivor. Winning horizons are upward closed, so failure at n − 1 excludes all smaller horizons.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Hypercube/LiminalBurning.Wins`
- Truth anchor: `D5/S3/Combinatorics/Graph/Hypercube/LiminalBurning.burningTime`
- Truth anchor: `D5/S3/Combinatorics/Graph/Hypercube/LiminalBurning.burning_time_eq`
