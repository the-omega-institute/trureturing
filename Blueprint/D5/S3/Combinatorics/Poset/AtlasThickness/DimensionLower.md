# Three ranks are necessary at positive length

## Abstract

Every realizer of a positive-length word order requires at least three ranks.

**Theorem 1.1 (A common tail forces three distinct reversals).**

Lean statement: `D5/S3/Combinatorics/Poset/AtlasThickness/DimensionLower.no_small_realizer`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Poset/AtlasThickness/DimensionLower.no_small_realizer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every positive length m and every d below three, there is no realizer with d ranks. Fix a common tail of length m minus one and vary the first letter. Each lower word is below the two upper words with other indices and incomparable with the upper word of its own index. Each of these three incomparable pairs requires a rank putting the upper word strictly before the lower word. If one rank did this for two indices, the two crossed weak comparisons and the two strict reversals would give a strict cycle. Choosing one reversing rank for each index thus gives an injection from Fin 3 into Fin d.

## References

- Truth anchor: `D5/S3/Combinatorics/Poset/AtlasThickness/DimensionLower.no_small_realizer`
- Dependency: [D5/S3/Combinatorics/Poset/AtlasThickness/WordOrder](WordOrder.md)
