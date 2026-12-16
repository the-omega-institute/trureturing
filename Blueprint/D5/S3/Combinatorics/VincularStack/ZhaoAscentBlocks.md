# The Shape of a Sortable Input

## Abstract

The first entry divides a sortable input into a low core and two blocks of larger entries.

**Theorem 1.1 (The two increasing blocks).**

Lean statement: `D5/S3/Combinatorics/VincularStack/ZhaoAscentBlocks.block_shape_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/VincularStack/ZhaoAscentBlocks.block_shape_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* William Zhao (2024). *Stack-sorting with Stacks Avoiding Vincular Patterns*. DOI: [10.1016/j.disc.2025.114834](https://doi.org/10.1016/j.disc.2025.114834). URL: <https://arxiv.org/abs/2410.17057v1>.

*Commentary.*

For a distinct input beginning with b, the smaller entries form a 213-avoiding word in their original order. The larger entries are in two increasing blocks, each of which may be empty. The first block comes immediately after b. Its entries exceed every entry of the second block, which comes immediately after the largest smaller entry. If there is no smaller entry, the suffix is increasing. This shape characterizes precisely the inputs whose output avoids 231.

## References

- Truth anchor: `D5/S3/Combinatorics/VincularStack/ZhaoAscentBlocks.block_shape_iff`
- Dependency: [D5/S3/Combinatorics/VincularStack/ZhaoAscentMachine](ZhaoAscentMachine.md)
