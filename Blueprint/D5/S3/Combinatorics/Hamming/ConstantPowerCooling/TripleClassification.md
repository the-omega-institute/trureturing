# Uniqueness of the triple multiplicities

## Abstract

Ten triples on six labels.

**Theorem 1.1 (Complementary multiplicities sum to one).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TripleClassification.complementary_triples`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TripleClassification.complementary_triples` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose ten triples cover each pair of six labels twice. For a partition into two triples the nine crossing pairs contribute eighteen incidences. Each mixed triple contributes two, leaving exactly one triple supported on one side.

**Theorem 1.2 (One pattern up to relabelling).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TripleClassification.triple_classification`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TripleClassification.triple_classification` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Triples through zero define a graph of degree two on five labels. The kernel checks the binary edge choices against twelve relabellings of the six-row pattern. Complementation determines the remaining multiplicities.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TripleClassification.complementary_triples`
- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TripleClassification.triple_classification`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/SixRowObstruction](SixRowObstruction.md)
