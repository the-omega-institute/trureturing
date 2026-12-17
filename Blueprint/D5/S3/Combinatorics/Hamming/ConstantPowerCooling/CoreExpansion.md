# Counting nonneighbors of core vertices

## Abstract

Restricted core losses give strict expansion outside the union of maximum cliques.

**Theorem 1.1 (Charging losses to newly covered vertices).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CoreExpansion.restricted_core_loss`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CoreExpansion.restricted_core_loss` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Delete a vertex x and take a clique Y whose nonneighbors among the other remaining vertices lie in N. Start with Y and intersect it successively with maximum cliques. At each step the lost vertices can replace the newly covered points of N in the incoming clique. Maximal size bounds the loss by the gain.

**Theorem 1.2 (Strict expansion into the common core).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CoreExpansion.maximum_core_expansion`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CoreExpansion.maximum_core_expansion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On 2r + 1 vertices assume the clique number is r + 1 and every pair can be avoided by an r-clique. Let C and U be the intersection and union of all maximum cliques. Deleting any point of C makes the avoiding r-cliques maximum. The restricted loss bound and Hajnal's inequality give exactly one fewer exterior point than core points. Every nonempty set of exterior points has strictly more collective nonneighbors in C. This proves the counting step of Research 23 directly.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CoreExpansion.maximum_core_expansion`
- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CoreExpansion.restricted_core_loss`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CliqueMajority](CliqueMajority.md)
