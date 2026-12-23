# Stratified Tight Frames Orbit

## Abstract

Permutation averages of squared Gram entries and centered moments.

**Theorem 1.1 (orbit_sum_sqGram).**

Lean statement: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Orbit.orbit_sum_sqGram`

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Orbit.orbit_sum_sqGram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For 0 < D and 1 < N, each distinct pair has mean squared absolute Gram entry equal to the Welch value when averaged over all label permutations with multiplicity.

**Definition 1.2 (Labels).**

Lean statement: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Orbit.Labels`

*Formalization.* `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Orbit.Labels` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

One increasing ordered representative for each unordered pair.

**Definition 1.3 (moment).**

Lean statement: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Orbit.moment`

*Formalization.* `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Orbit.moment` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The squared Gram entry minus the Welch value for an increasing pair.

**Theorem 1.4 (continuous_moment).**

Lean statement: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Orbit.continuous_moment`

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Orbit.continuous_moment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The centered moment coordinates depend continuously on the synthesis matrix.

**Definition 1.5 (permute).**

Lean statement: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Orbit.permute`

*Formalization.* `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Orbit.permute` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Relabeling the columns of a matrix UNTF produces a matrix UNTF.

**Theorem 1.6 (permute_one).**

Lean statement: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Orbit.permute_one`

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Orbit.permute_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The identity permutation leaves the frame fixed.

**Definition 1.7 (momentVector).**

Lean statement: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Orbit.momentVector`

*Formalization.* `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Orbit.momentVector` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The vector of centered moments indexed by increasing label pairs.

**Theorem 1.8 (continuous_momentVector).**

Lean statement: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Orbit.continuous_momentVector`

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Orbit.continuous_momentVector` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The Euclidean moment map is continuous.

**Theorem 1.9 (sum_momentVector_orbit).**

Lean statement: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Orbit.sum_momentVector_orbit`

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Orbit.sum_momentVector_orbit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For 0 < D and 1 < N, summing the centered moment vectors over all permutations of the N labels gives zero. Each permutation contributes a term, including when two permutations give the same frame.

**Theorem 1.10 (isSUNTF_of_sum_momentVector_eq_zero).**

Lean statement: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Orbit.isSUNTF_of_sum_momentVector_eq_zero`

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Orbit.isSUNTF_of_sum_momentVector_eq_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A positive tuple of UNTFs with zero total moment has the prescribed stratification.

## References

- Truth anchor: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Orbit.Labels`
- Truth anchor: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Orbit.continuous_moment`
- Truth anchor: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Orbit.continuous_momentVector`
- Truth anchor: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Orbit.isSUNTF_of_sum_momentVector_eq_zero`
- Truth anchor: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Orbit.moment`
- Truth anchor: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Orbit.momentVector`
- Truth anchor: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Orbit.orbit_sum_sqGram`
- Truth anchor: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Orbit.permute`
- Truth anchor: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Orbit.permute_one`
- Truth anchor: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Orbit.sum_momentVector_orbit`
- Dependency: [D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Basic](Basic.md)
