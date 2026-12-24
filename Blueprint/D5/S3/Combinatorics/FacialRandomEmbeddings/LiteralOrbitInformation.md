# Orbit information of the literal signed-word experiment

## Abstract

Orbit information of the literal signed-word experiment

**Theorem 1.1 (Full pins at zero excess give the actual eighteen-letter product word space).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralOrbitInformation.literal_full_pin_product`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralOrbitInformation.literal_full_pin_product` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All eighteen native cap flags carry exactly one owned mark. The two-cap cyclic transport identifies literal marks with local ones; hence the fully pinned zero-excess ensemble has no extra conditions on these words.

**Theorem 1.2 (Cap-mask or cap-count observation loses raw-word information).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralOrbitInformation.literal_symmetric_raw_tv_obstruction`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralOrbitInformation.literal_symmetric_raw_tv_obstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The eighteen distinct constant native cap words yield permutation-invariant singleton restrictions with an identical full mask and cap count. Every common word decoder has total variation error at least 17/18 against one such restriction, uniformly in the word length and pin set.

**Theorem 1.3 (Constant observation has a sharp finite-class minimax loss).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralOrbitInformation.sharp_constant_experiment`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralOrbitInformation.sharp_constant_experiment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a nonempty finite set of indistinguishable labels the worst error is at least one minus the reciprocal number of labels, attained by a uniform label decision.

**Theorem 1.4 (The full tag histogram is exactly the permutation orbit invariant).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralOrbitInformation.rawHistogram_iff_orbit`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralOrbitInformation.rawHistogram_iff_orbit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Equality of histograms yields a site permutation by assembling independent fibre equivalences; site permutations preserve all counts.

**Theorem 1.5 (One histogram kernel restores all symmetric raw-word conditional laws).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralOrbitInformation.literal_histogram_sufficient_raw`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralOrbitInformation.literal_histogram_sufficient_raw` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The same uniform fibre law reconstructs the complete ordered words simultaneously over every nonempty permutation-invariant restriction of the physical ensemble. The result distinguishes count-to-mask sufficiency from full-word sufficiency.

**Theorem 1.6 (The number of unordered native cap classes is the exact stars-and-bars count).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralOrbitInformation.literal_native_cap_orbit_count`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralOrbitInformation.literal_native_cap_orbit_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual eighteen-letter cap alphabet yields the number of multisets of the given word length, and every class has a legal literal physical representative.

**Theorem 1.7 (Sharp raw-word minimax over every symmetric full-pin zero-excess restriction).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralOrbitInformation.literal_native_cap_symmetric_minimax`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralOrbitInformation.literal_native_cap_symmetric_minimax` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The sharp worst-case total variation error is one minus the reciprocal number of native cap orbits. Orbit-uniform laws force the lower bound, and equal-orbit weighting with uniform conditional words attains it over every nonempty permutation-invariant restriction. The decoder here ranges over the actual native cap alphabet words, identified with the full-pin physical ensemble.

## References

- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralOrbitInformation.literal_full_pin_product`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralOrbitInformation.literal_histogram_sufficient_raw`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralOrbitInformation.literal_native_cap_orbit_count`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralOrbitInformation.literal_native_cap_symmetric_minimax`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralOrbitInformation.literal_symmetric_raw_tv_obstruction`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralOrbitInformation.rawHistogram_iff_orbit`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralOrbitInformation.sharp_constant_experiment`
- Dependency: [D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralExchangeableExperiments](LiteralExchangeableExperiments.md)
