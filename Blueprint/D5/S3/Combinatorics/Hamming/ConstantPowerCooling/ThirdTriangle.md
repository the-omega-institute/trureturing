# The third factor

## Abstract

Triangle forcing for exterior row classes.

**Theorem 1.1 (Two triangular factors force a third).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ThirdTriangle.third_triangle`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ThirdTriangle.third_triangle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In a decomposition of the complete graph on seven vertices into three degree-two factors, let red and green each contain a triangle. Their intersection has at most one vertex because they share no edge. Every edge between their exclusive vertices must be blue. Blue degree two forces one shared vertex and a blue four-cycle on the exclusive pairs. The remaining three vertices, including the shared vertex, form the blue triangle. The proof only needs degree two for blue and the specified triangle neighborhoods for red and green.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ThirdTriangle.third_triangle`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ExteriorIncidence](ExteriorIncidence.md)
