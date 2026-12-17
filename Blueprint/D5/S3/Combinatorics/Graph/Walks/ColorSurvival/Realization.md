# Simple regular graphs from profiles

## Abstract

Reciprocal integer stub counts admit a finite simple regular realization.

**Theorem 1.1 (Realizing integer profiles).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/ColorSurvival/Realization.integer_profile_realization`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/ColorSurvival/Realization.integer_profile_realization` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let the type and profile sets be finite. Each profile has a base type, a natural multiplicity and a natural neighbor count for each type. Assume positive degree, at least one positive multiplicity, total neighbor count d at each profile, and equal total stubs in the two directions for every pair of base types. The realization is a nonempty finite simple d-regular graph. Every vertex has its prescribed neighbor counts and the number of vertices in any collection of profiles is 2d times the sum of their multiplicities. Two sheets accommodate stubs within a type, and distinct cyclic offsets separate parallel edges while preserving incident edges at every lifted vertex.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/ColorSurvival/Realization.integer_profile_realization`
