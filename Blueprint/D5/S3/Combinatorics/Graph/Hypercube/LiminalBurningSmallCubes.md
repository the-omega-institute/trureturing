# Three- and four-liminal burning on small hypercubes

## Abstract

At capacities three and four, the persistent burning times in dimensions four, five and six are four, five and five.

**Definition 1.1 (Opening menu for the Saboteur).**

Lean statement: `D5/S3/Combinatorics/Graph/Hypercube/LiminalBurningSmallCubes.star`

*Formalization.* `D5/S3/Combinatorics/Graph/Hypercube/LiminalBurningSmallCubes.star` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Anthony Bonato, Trent G. Marbach, John Marcoux, and Teddy Mishura (2025). *Between Burning and Cooling: Liminal Burning on Graphs*. DOI: [10.1016/j.disc.2026.115198](https://doi.org/10.1016/j.disc.2026.115198). URL: <https://arxiv.org/pdf/2505.10727v1>.

*Commentary.*

The opening menu consists of the empty vertex and k − 1 coordinate singletons. A reply translates the board so that the first ignition is at the empty vertex. The opening and second menus force the next eligible ignition to have normalized weight two, including any old reveal still eligible.

**Theorem 1.2 (Exact times in dimensions four through six).**

Lean statement: `D5/S3/Combinatorics/Graph/Hypercube/LiminalBurningSmallCubes.burning_numbers`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Hypercube/LiminalBurningSmallCubes.burning_numbers` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Anthony Bonato, Trent G. Marbach, John Marcoux, and Teddy Mishura (2025). *Between Burning and Cooling: Liminal Burning on Graphs*. DOI: [10.1016/j.disc.2026.115198](https://doi.org/10.1016/j.disc.2026.115198). URL: <https://arxiv.org/pdf/2505.10727v1>.

*Commentary.*

For each k equal to three or four, the least winning horizons on the four-, five- and six-cubes are 4, 5 and 5 respectively. The Saboteur's checked menus leave at least two survivors before the last ignition of each excluded horizon. The five-dimensional face supplies the early menus in dimensions five and six.

On the six-cube, normalize the first three ignitions. After the fifth spread their fires leave at most two survivors. When there are two, precisely two vertices unburned after the fourth spread have closed unit neighborhoods missing both. With capacity at least three, the Arsonist can choose a fourth ignition that reaches a survivor when one is needed, and finish in round five.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Hypercube/LiminalBurningSmallCubes.burning_numbers`
- Truth anchor: `D5/S3/Combinatorics/Graph/Hypercube/LiminalBurningSmallCubes.star`
- Dependency: [D5/S3/Combinatorics/Graph/Hypercube/LiminalBurning](LiminalBurning.md)
