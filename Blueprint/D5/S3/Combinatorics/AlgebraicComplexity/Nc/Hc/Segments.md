# Rows of segments joined by exclusive-or gadgets

## Abstract

Rows of segments joined by exclusive-or gadgets

A row of segments is closed to a cycle. Every segment offers some options, and each option is a path from the head of the segment to the head of the next one. An exclusive-or gadget has three vertices, two tips and a middle one, with edges both ways between each tip and the middle. It joins two options: one runs through it in one direction, the other in the opposite one. The cycles through all vertices correspond to the selections of one option in every segment that use every gadget exactly once.

**Theorem 1.1 (hcSum_weight).**

Lean statement: `D5/S3/Combinatorics/AlgebraicComplexity/Nc/Hc/Segments.hcSum_weight`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AlgebraicComplexity/Nc/Hc/Segments.hcSum_weight` (`✓ std3`). ∎

*Citation.* Claude (Anthropic) (2026). *VP ≠ VNP over every field*. URL: <https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/paper.pdf>.

*Commentary.*

The sum over the cycles through all vertices of the products of the edge weights is the sum over the selections that use every gadget exactly once of the products of the weights of the selected options, provided that no two options of one segment avoid all gadgets.

## References

- Truth anchor: `D5/S3/Combinatorics/AlgebraicComplexity/Nc/Hc/Segments.hcSum_weight`
- Dependency: [D5/S3/Combinatorics/AlgebraicComplexity/Nc/Rate/Defs](../Rate/Defs.md)
