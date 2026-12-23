# Persistent liminal burning and the two-liminal strategy

## Abstract

The persistent reveal game has a capacity parameter. At capacity two its least winning horizon is the dimension on cubes of dimensions two through six.

**Definition 1.1 (Winning within a given horizon).**

Lean statement: `D5/S3/Combinatorics/Graph/Hypercube/LiminalBurning.Wins`

*Formalization.* `D5/S3/Combinatorics/Graph/Hypercube/LiminalBurning.Wins` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Anthony Bonato, Trent G. Marbach, John Marcoux, and Teddy Mishura (2025). *Between Burning and Cooling: Liminal Burning on Graphs*. DOI: [10.1016/j.disc.2026.115198](https://doi.org/10.1016/j.disc.2026.115198). URL: <https://arxiv.org/pdf/2505.10727v1>.

*Commentary.*

A vertex is a set of coordinates. Neighbors differ in one coordinate. Each round first propagates fire across one edge from every previously burned vertex. If the cube remains unfinished, a legal menu consists of k fresh vertices, or the entire fresh set when it has fewer than k vertices.

A fresh vertex is unburned after propagation and has never been revealed. The Arsonist may ignite any unburned vertex revealed by that point, including an earlier reveal. Bounded victory requires an eligible winning reply to every legal menu. A completed spread ends the round.

**Definition 1.2 (Least winning horizon).**

Lean statement: `D5/S3/Combinatorics/Graph/Hypercube/LiminalBurning.burningTime`

*Formalization.* `D5/S3/Combinatorics/Graph/Hypercube/LiminalBurning.burningTime` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Anthony Bonato, Trent G. Marbach, John Marcoux, and Teddy Mishura (2025). *Between Burning and Cooling: Liminal Burning on Graphs*. DOI: [10.1016/j.disc.2026.115198](https://doi.org/10.1016/j.disc.2026.115198). URL: <https://arxiv.org/pdf/2505.10727v1>.

*Commentary.*

Take the infimum of the winning horizons from the empty burned and revealed sets. The winning set is nonempty in the ranges of the exact theorems.

**Definition 1.3 (Explicit pair strategies).**

Lean statement: `D5/S3/Combinatorics/Graph/Hypercube/LiminalBurning.tableStrategy`

*Formalization.* `D5/S3/Combinatorics/Graph/Hypercube/LiminalBurning.tableStrategy` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Anthony Bonato, Trent G. Marbach, John Marcoux, and Teddy Mishura (2025). *Between Burning and Cooling: Liminal Burning on Graphs*. DOI: [10.1016/j.disc.2026.115198](https://doi.org/10.1016/j.disc.2026.115198). URL: <https://arxiv.org/pdf/2505.10727v1>.

*Commentary.*

The strategy tree chooses a pair in each internal node and has one branch for each reply. A leaf specifies a surviving vertex. The checker uses the distance from previous sources to test freshness, the burning of older reveals and the survivor at the deadline.

**Theorem 1.4 (Exact two-liminal time).**

Lean statement: `D5/S3/Combinatorics/Graph/Hypercube/LiminalBurning.burning_time_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Hypercube/LiminalBurning.burning_time_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Anthony Bonato, Trent G. Marbach, John Marcoux, and Teddy Mishura (2025). *Between Burning and Cooling: Liminal Burning on Graphs*. DOI: [10.1016/j.disc.2026.115198](https://doi.org/10.1016/j.disc.2026.115198). URL: <https://arxiv.org/pdf/2505.10727v1>.

*Commentary.*

At capacity two, the least winning horizon is n whenever 2 ≤ n ≤ 6. After the spread in round n only the first source's antipode can remain unburned. That antipode is either already revealed or must be offered as the sole fresh vertex.

The lower bound uses the checked pair strategies through round n − 1. At every branch, older reveals have burned after propagation so either reply from the pair leads to the checked child. Winning horizons are upward closed.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Hypercube/LiminalBurning.Wins`
- Truth anchor: `D5/S3/Combinatorics/Graph/Hypercube/LiminalBurning.burningTime`
- Truth anchor: `D5/S3/Combinatorics/Graph/Hypercube/LiminalBurning.burning_time_eq`
- Truth anchor: `D5/S3/Combinatorics/Graph/Hypercube/LiminalBurning.tableStrategy`
