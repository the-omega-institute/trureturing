# Feedback affinity for affine qubits

## Abstract

Pauli Z minimizes the measured affinity of two opposite affine qubit biases. A common finite feedback policy propagates the affinity bound and its quantitative slack to the full prefix law.

For s²+b²≤1, the state at bias b is (I+sX+bZ)/2. The two outcome masses are evaluated on the same finite POVM, or on the same prefix-dependent POVM in a feedback protocol. Write r=√(1−b²). The single-round affinity is at least r, and the bound on a prefix of length n is rⁿ.

**Lemma 1.1 (Prefix probabilities).**

Lean statement: `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.prefixMass_probability`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.prefixMass_probability` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If every setting gives nonnegative masses summing to one at a parameter, then the prefix at each depth has that same property. The extension equivalence enumerates every prefix and conditional outcome exactly once.

**Theorem 1.2 (Conditional affinity recursion).**

Lean statement: `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.prefix_bhattacharyya_succ`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.prefix_bhattacharyya_succ` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each history at depth n, multiply the geometric mean of its two masses by the conditional affinity of the selected setting. The sum of these products is the affinity at depth n+1. Local masses only need to be nonnegative. The geometric-mean factor vanishes if either history mass is zero. Outcome types may depend on the choice.

**Theorem 1.3 (Iterated affinity lower bound).**

Lean statement: `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.pow_le_prefix_bhattacharyya`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.pow_le_prefix_bhattacharyya` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A nonnegative lower bound f on every setting's conditional affinity gives fⁿ as a lower bound on the prefix affinity at depth n. The induction starts from the unique empty prefix of unit mass.

**Theorem 1.4 (Prefix overlap).**

Lean statement: `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.prefixOverlap_ge_of_affinity`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.prefixOverlap_ge_of_affinity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For two arbitrary parameters with normalized nonnegative laws, if every setting's affinity is at least f with 0≤f≤1, the sum of the smaller history masses at depth n is at least 1−√(1−f²ⁿ). The proof uses the finite total variation and affinity inequality for the actual prefix laws.

**Theorem 1.5 (Two-sign Fisher bound from affinity).**

Lean statement: `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.worstSignFisher_le_of_affinity`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.worstSignFisher_le_of_affinity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At opposite parameters with regular laws, suppose every setting has individual Fisher caps Q and a two-sign average cap C, with C≤Q. For a uniform affinity floor 0≤f≤1, the lesser transcript information through n rounds is at most nQ minus (Q−C) times the sum of 1−√(1−f²ⁱ) over i from zero through n−1.

**Lemma 1.6 (Affine support on the disk).**

Lean statement: `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.affine_le_sqrt_of_disk`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.affine_le_sqrt_of_disk` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under s²+b²≤1, b²<1, and x²+z²≤1, the square root of (1+sx)²−b²z² is at least r+sx/r. For a nonnegative affine term compare squares. A negative affine term is bounded by the nonnegative square root.

**Theorem 1.7 (Quantitative disk gap).**

Lean statement: `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.affine_sqrt_gap_ge_of_disk`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.affine_sqrt_gap_ge_of_disk` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On the same disks with b²<1, the gap above r+sx/r is at least (b²/4)·[(1−x²−z²)+(1−s²/r²)x²]. The square difference factors into the gap and a sum bounded above by four.

**Theorem 1.8 (Centered weighted affinity).**

Lean statement: `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.weighted_affinity_ge`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.weighted_affinity_ge` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For s²+b²≤1 and disk coordinates with nonnegative weights summing to one and weighted x-coordinate zero, the weighted geometric-mean factors sum to at least r. The proof at b²=1 uses nonnegativity directly.

**Lemma 1.9 (Physical affine state).**

Lean statement: `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.affineQubitState_physical`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.affineQubitState_physical` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If s²+b²≤1, the affine qubit matrix is positive semidefinite and has trace one.

**Lemma 1.10 (Normalized single-round masses).**

Lean statement: `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.bornMass_probability`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.bornMass_probability` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finite POVM and a physical affine state, each real Born mass is nonnegative and their sum is one.

**Lemma 1.11 (Positive effect weights).**

Lean statement: `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.effectWeight_nonneg`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.effectWeight_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a positive semidefinite qubit effect, half the real trace is nonnegative.

**Lemma 1.12 (Disk of a positive effect).**

Lean statement: `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.effect_disk`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.effect_disk` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a positive semidefinite qubit effect the normalized real X and Z coordinates obey x²+z²≤1. Division at zero trace gives zero coordinates.

**Lemma 1.13 (Born coordinates).**

Lean statement: `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.bornMass_coordinates`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.bornMass_coordinates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The mass of an outcome at any real s and b is w(1+sx+bz), including when w=0. Half the real trace gives w, and the two normalized coordinates come from the real off-diagonal entry and the difference of diagonal entries.

**Lemma 1.14 (Total weight).**

Lean statement: `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.sum_effectWeight`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.sum_effectWeight` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

POVM completeness gives a total effect weight of one.

**Lemma 1.15 (Centered transverse coordinate).**

Lean statement: `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.sum_weighted_effectX`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.sum_weighted_effectX` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

POVM completeness gives a weighted sum of the X coordinates equal to zero.

**Lemma 1.16 (Geometric mean of Born masses).**

Lean statement: `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.bornMass_geometric_mean`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.bornMass_geometric_mean` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the same POVM effect at opposite biases, the square root of the product of the two Born masses is w times the square root of (1+sx)²−b²z².

**Lemma 1.17 (Outcome affinity lower bound).**

Lean statement: `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.bornMass_geometric_mean_ge`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.bornMass_geometric_mean_ge` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With s²+b²≤1 and b²<1, the geometric-mean contribution of an outcome is at least w(r+sx/r). This also holds at zero weight.

**Theorem 1.18 (Minimum physical affinity).**

Lean statement: `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.born_bhattacharyya_ge`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.born_bhattacharyya_ge` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any finite POVM on the physical pair (I+sX±bZ)/2, the measured affinity is at least r.

**Theorem 1.19 (Physical affinity gap).**

Lean statement: `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.born_bhattacharyya_gap_ge`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.born_bhattacharyya_gap_ge` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If s²+b²≤1 and b²<1, the single-round affinity minus r is at least b²/4 times the sum of the disk and transverse-coordinate slack weighted by the effect weights.

**Theorem 1.20 (Attainment by Pauli Z).**

Lean statement: `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.zPOVM_bhattacharyya`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.zPOVM_bhattacharyya` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For real s and b, the affinity expression for the computational-basis POVM equals √(1−b²). In the physical range, this attains the lower bound.

**Theorem 1.21 (Equality in effect coordinates).**

Lean statement: `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.born_bhattacharyya_eq_iff_z_coordinates`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.born_bhattacharyya_eq_iff_z_coordinates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If s²+b²<1 and b is nonzero, the affinity equals r exactly when every positive-weight effect has x=0 and z²=1.

**Theorem 1.22 (Equality as a measurement refinement).**

Lean statement: `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.born_bhattacharyya_eq_iff_z_support`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.born_bhattacharyya_eq_iff_z_support` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the same strict assumptions, the minimizing POVMs are exactly those whose effects are nonnegative multiples of either computational-basis projector. The condition includes zero effects.

**Lemma 1.23 (Affine Born curve).**

Lean statement: `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.affineBornLaw_probability`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.affineBornLaw_probability` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each available setting, the probabilities at t are its actual finite Born masses at b=at. They are nonnegative and normalized whenever s²+(at)²≤1.

**Theorem 1.24 (Accumulated physical affinity gap).**

Lean statement: `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.prefix_bhattacharyya_affine_gap_ge`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.prefix_bhattacharyya_affine_gap_ge` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Set b=aθ, assume s²+b²≤1 and b²<1, and evaluate the affine Born curve at θ and −θ. The depth-n affinity minus rⁿ is at least b²/4 times the sum of the local POVM defects. At depth k<n each defect is weighted by the geometric mean of its two history masses and by rⁿ⁻¹⁻ᵏ.

**Theorem 1.25 (Fisher bound for affine qubit feedback).**

Lean statement: `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.worstSignFisher_affine_le`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.worstSignFisher_affine_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the actual affine Born curve at opposite parameters θ and −θ with s²+(aθ)²≤1, assume regularity at both signs, individual Fisher caps Q, and an average cap C≤Q for every setting. The smaller n-round Fisher information is at most nQ minus (Q−C) times the sum of 1−√(1−(1−(aθ)²)ⁱ) over i from zero through n−1.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.affineBornLaw_probability`
- Truth anchor: `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.affineQubitState_physical`
- Truth anchor: `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.affine_le_sqrt_of_disk`
- Truth anchor: `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.affine_sqrt_gap_ge_of_disk`
- Truth anchor: `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.bornMass_coordinates`
- Truth anchor: `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.bornMass_geometric_mean`
- Truth anchor: `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.bornMass_geometric_mean_ge`
- Truth anchor: `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.bornMass_probability`
- Truth anchor: `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.born_bhattacharyya_eq_iff_z_coordinates`
- Truth anchor: `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.born_bhattacharyya_eq_iff_z_support`
- Truth anchor: `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.born_bhattacharyya_gap_ge`
- Truth anchor: `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.born_bhattacharyya_ge`
- Truth anchor: `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.effectWeight_nonneg`
- Truth anchor: `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.effect_disk`
- Truth anchor: `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.pow_le_prefix_bhattacharyya`
- Truth anchor: `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.prefixMass_probability`
- Truth anchor: `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.prefixOverlap_ge_of_affinity`
- Truth anchor: `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.prefix_bhattacharyya_affine_gap_ge`
- Truth anchor: `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.prefix_bhattacharyya_succ`
- Truth anchor: `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.sum_effectWeight`
- Truth anchor: `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.sum_weighted_effectX`
- Truth anchor: `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.weighted_affinity_ge`
- Truth anchor: `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.worstSignFisher_affine_le`
- Truth anchor: `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.worstSignFisher_le_of_affinity`
- Truth anchor: `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity.zPOVM_bhattacharyya`
- Dependency: [D5/S3/Analytic/Probability/AdaptiveTranscriptFisher](../../../Analytic/Probability/AdaptiveTranscriptFisher.md)
- Dependency: [D5/S3/Quantum/CommutingMidpoint](../../CommutingMidpoint.md)
- Dependency: [D5/S3/Quantum/ProcessReconstruction/LiuWildProductProbes](../../ProcessReconstruction/LiuWildProductProbes.md)
- Dependency: [D5/S3/TotalVariation/Bhattacharyya](../../../TotalVariation/Bhattacharyya.md)
