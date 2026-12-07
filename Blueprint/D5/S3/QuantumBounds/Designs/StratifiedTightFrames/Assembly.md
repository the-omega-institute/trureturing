# Stratified Tight Frames Assembly

## Abstract

Compact invariant frame families give eventual SUNTF existence.

**Theorem 1.1 (eventual_suntf_of_compact_invariant).**

Lean statement: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Assembly.eventual_suntf_of_compact_invariant`

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Assembly.eventual_suntf_of_compact_invariant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For 0 < D and 1 < N, a compact, path-connected family K of UNTFs invariant under all column permutations has a positive threshold. At every layer count R at or above it, there is a SUNTF with all R layers in K.

**Theorem 1.2 (compact_invariant_real).**

Lean statement: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Assembly.compact_invariant_real`

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Assembly.compact_invariant_real` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For 1 < D < N, a real vector UNTF of N − D vectors in dimension D and a basis yield a compact, path-connected family of real N-column UNTF matrices invariant under column permutations.

**Theorem 1.3 (eventual_suntf_real_of_smaller_untf).**

Lean statement: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Assembly.eventual_suntf_real_of_smaller_untf`

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Assembly.eventual_suntf_real_of_smaller_untf` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For 1 < D < N, a real vector UNTF of N − D vectors in dimension D gives a positive threshold for real SUNTFs with N labels at every layer count at or above it.

**Theorem 1.4 (eventual_suntf_real_complex_of_smaller_untf).**

Lean statement: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Assembly.eventual_suntf_real_complex_of_smaller_untf`

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Assembly.eventual_suntf_real_complex_of_smaller_untf` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For 1 < D and 2D ≤ N, an existing real D-by-(N − D) UNTF matrix gives one positive threshold for both real and complex D-by-N SUNTF stacks.

## References

- Truth anchor: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Assembly.compact_invariant_real`
- Truth anchor: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Assembly.eventual_suntf_of_compact_invariant`
- Truth anchor: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Assembly.eventual_suntf_real_complex_of_smaller_untf`
- Truth anchor: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Assembly.eventual_suntf_real_of_smaller_untf`
- Dependency: [D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Connected](Connected.md)
- Dependency: [D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Orbit](Orbit.md)
- Dependency: [D5/S3/QuantumBounds/Designs/StratifiedTightFrames/RealExistence](RealExistence.md)
- Dependency: [D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Reduction](Reduction.md)
- Dependency: [D5/S3/Topology/EqualWeightDesign/Existence](../../../Topology/EqualWeightDesign/Existence.md)
