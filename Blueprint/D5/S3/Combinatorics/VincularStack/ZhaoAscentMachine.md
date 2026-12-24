# The 1-32 and 12-3 Stack

## Abstract

A sortable run drains all entries except the first in decreasing order.

**Theorem 1.1 (The order of the output).**

Lean statement: `D5/S3/Combinatorics/VincularStack/ZhaoAscentMachine.output_avoids_iff_descending`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/VincularStack/ZhaoAscentMachine.output_avoids_iff_descending` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* William Zhao (2024). *Stack-sorting with Stacks Avoiding Vincular Patterns*. DOI: [10.1016/j.disc.2025.114834](https://doi.org/10.1016/j.disc.2025.114834). URL: <https://arxiv.org/abs/2410.17057v1>.

*Commentary.*

For a nonempty list of distinct input values, the output avoids 231 exactly when the first input is the last output and all the other entries appear in strictly decreasing order. The first guard looks for an adjacent descent above the incoming value. The second guard looks for a value above the current top when the incoming value is smaller than the top. These guards preserve the first input at the bottom of the stack.

## References

- Truth anchor: `D5/S3/Combinatorics/VincularStack/ZhaoAscentMachine.output_avoids_iff_descending`
- Dependency: [D5/S3/Combinatorics/VincularStack/AdjacentPeakMachine](AdjacentPeakMachine.md)
