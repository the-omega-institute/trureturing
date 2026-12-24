# Simultaneous extension in a pair-avoiding shadow

## Abstract

The common core and the exterior of all maximum cliques admit the same extension.

**Theorem 1.1 (Extending the core and exterior together).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ShadowExtension.shadow_common_extension`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ShadowExtension.shadow_common_extension` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take an r-uniform family on 2r + 1 vertices avoiding each pair. Assume its shadow has clique number r + 1. For each exterior vertex choose a largest tight core block containing a fixed core point whose exterior witness omits the vertex. Strict expansion makes overlapping blocks merge. Two such divisions of the core separate a common pair. Avoiding this pair forces both exterior vertices into one member. Completing its part in the maximum-clique union with the core gives a maximum clique. Majority gluing then provides one extension for all exterior vertices, as proposed in Research 23.

**Theorem 1.2 (A nine-clique through all exterior vertices).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ShadowExtension.shadow_common_extension_19`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ShadowExtension.shadow_common_extension_19` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For nine-sets on nineteen vertices with shadow clique number ten, the vertices outside every ten-clique extend to a nine-clique. The same added vertices extend the common core to a ten-clique. The two cliques can overlap and the nine-clique need not be an original member.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ShadowExtension.shadow_common_extension`
- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ShadowExtension.shadow_common_extension_19`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CliqueMajority](CliqueMajority.md)
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CoreExpansion](CoreExpansion.md)
