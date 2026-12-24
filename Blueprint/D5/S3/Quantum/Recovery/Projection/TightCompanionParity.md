# Tight companion clock-twirl spectral parity

## Abstract

Tight companion clock-twirl spectral parity

**Theorem 1.1 (Involution forces pairwise oriented triangle cancellation).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/TightCompanionParity.triangle_cancellation`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/TightCompanionParity.triangle_cancellation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Three off-diagonal entries of the square of a zero-diagonal Hermitian involution force the two exact complex triangle-sum cancellations.

**Theorem 1.2 (Cyclic weighting preserves triangle cancellation).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/TightCompanionParity.weighted_triangle_cancellation`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/TightCompanionParity.weighted_triangle_cancellation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The oriented adjacent and opposite weights reduce all four increasing triangle products to the same complex multiplier. No nonzero overlap assumption is used.

**Theorem 1.3 (Four-root cubic trace factors under zero linear trace).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/TightCompanionParity.cubic_trace_factor`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/TightCompanionParity.cubic_trace_factor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The sum of the four real cubes equals three times the three pair sums through the first root, exactly.

**Theorem 1.4 (Each real root has an opposite partner).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/TightCompanionParity.cubic_trace_opposite`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/TightCompanionParity.cubic_trace_opposite` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Vanishing first and third power sums force one of those three pair sums to vanish.

**Theorem 1.5 (One-sided spectral bound becomes two-sided).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/TightCompanionParity.cubic_trace_symmetric_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/TightCompanionParity.cubic_trace_symmetric_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An opposite partner turns a common lower eigenvalue bound of minus one half into the upper bound of one half.

**Theorem 1.6 (Normalized spectral Rayleigh mass forces the half threshold).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/TightCompanionParity.calibrated_half_threshold`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/TightCompanionParity.calibrated_half_threshold` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A convex normalized average of four parity-paired eigenvalues cannot exceed one half; the calibrated Rayleigh inequality then gives t at least one half.

**Theorem 1.7 (Literal cubic trace is the sum of oriented triangles).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/TightCompanionParity.trace_cube_triangles`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/TightCompanionParity.trace_cube_triangles` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The finite triple matrix-entry sum expands into the four oriented triangle products and their conjugates, each repeated three times.

**Theorem 1.8 (Real-weighted clock twirl is Hermitian).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/TightCompanionParity.twirl_hermitian`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/TightCompanionParity.twirl_hermitian` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Entrywise conjugation of the three weighted clock-shift terms preserves the Hermitian relation.

**Theorem 1.9 (Exact three-weight four-clock upper-triangle formula).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/TightCompanionParity.twirl_upper_entries`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/TightCompanionParity.twirl_upper_entries` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All six literal upper entries of the clock twirl are derived, including the conjugated adjacent multiplier for the closing edge.

**Theorem 1.10 (Literal clock twirl has zero cubic trace).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/TightCompanionParity.tight_twirl_trace_cube_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/TightCompanionParity.tight_twirl_trace_cube_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a zero-diagonal Hermitian involution, the actual Fin 4 triple sum vanishes after clock twirling, from the matrix square equations.

**Theorem 1.11 (The four roots pair with signs and multiplicities).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/TightCompanionParity.cubic_trace_pairs`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/TightCompanionParity.cubic_trace_pairs` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The opposite partner relation and zero sum also pair the two remaining roots.

**Theorem 1.12 (The characteristic root product is even).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/TightCompanionParity.cubic_trace_even_root_product`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/TightCompanionParity.cubic_trace_even_root_product` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The complete four-root product is invariant when signs of the four roots are reversed; no polynomial root sorting is required.

**Theorem 1.13 (Literal twirl has zero linear trace).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/TightCompanionParity.tight_twirl_trace_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/TightCompanionParity.tight_twirl_trace_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Twirl preserves a zero diagonal, so the finite trace is zero.

**Theorem 1.14 (Tight-companion parity gives calibrated half-threshold).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/TightCompanionParity.tight_twirl_spectral_threshold`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/TightCompanionParity.tight_twirl_spectral_threshold` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual clock-twirl matrix entries supply both zero traces. Given faithful spectral trace identities, lower bounds on the four eigenvalues, and the normalized spectral Rayleigh inequality, the calibrated threshold is at least one half. Extraction of those premises from the physical Gram and an orthonormal eigenbasis, and the existing exact-half attaining witness, are the separate written assembly. This does not claim unrestricted RT.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/Projection/TightCompanionParity.calibrated_half_threshold`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/TightCompanionParity.cubic_trace_even_root_product`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/TightCompanionParity.cubic_trace_factor`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/TightCompanionParity.cubic_trace_opposite`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/TightCompanionParity.cubic_trace_pairs`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/TightCompanionParity.cubic_trace_symmetric_bound`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/TightCompanionParity.tight_twirl_spectral_threshold`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/TightCompanionParity.tight_twirl_trace_cube_zero`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/TightCompanionParity.tight_twirl_trace_zero`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/TightCompanionParity.trace_cube_triangles`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/TightCompanionParity.triangle_cancellation`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/TightCompanionParity.twirl_hermitian`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/TightCompanionParity.twirl_upper_entries`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/TightCompanionParity.weighted_triangle_cancellation`
