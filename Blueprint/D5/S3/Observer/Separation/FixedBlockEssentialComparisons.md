# Cartesian interval locality, exact weighted stability, and median cut structure

## Abstract

Unique minimal essential comparison graph of arbitrary observed product support

**Theorem 1.1 (A third Cartesian interval point strictly lowers both Hamming distances).**

Lean statement: `D5/S3/Observer/Separation/FixedBlockEssentialComparisons.between_lt`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Separation/FixedBlockEssentialComparisons.between_lt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every coordinate of the intermediate point equals one endpoint coordinate. If neither endpoint is the intermediate point, each of the two differing-coordinate sets is a strict subset of the original. This gives the well-founded measure for recursive interpolation.

**Theorem 1.2 (Every essential comparison is necessary already for binary labels and codes).**

Lean statement: `D5/S3/Observer/Separation/FixedBlockEssentialComparisons.essential_of_universal_binary`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Separation/FixedBlockEssentialComparisons.essential_of_universal_binary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At a missing essential edge, collapse the two endpoint coordinate choices together into the same Boolean bit. Their Cartesian code fibre contains no other observed point. Label just one endpoint true; no permitted same-code comparison detects the discrepancy. Symmetry of comparison makes the missing edge necessary.

**Theorem 1.3 (All essential comparisons suffice for arbitrary observed product support).**

Lean statement: `D5/S3/Observer/Separation/FixedBlockEssentialComparisons.fibre_of_contains_essential`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Separation/FixedBlockEssentialComparisons.fibre_of_contains_essential` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For two same-code observed endpoints, either their essential comparison directly equates labels or a third observed point in their Cartesian interval has the same code. Strong induction on the differing-coordinate count then equates both smaller pairs, without requiring ordinary rook connectivity.

**Theorem 1.4 (A comparison graph is universally sufficient exactly when it contains every essential edge).**

Lean statement: `D5/S3/Observer/Separation/FixedBlockEssentialComparisons.universal_binary_iff_contains_essential`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Separation/FixedBlockEssentialComparisons.universal_binary_iff_contains_essential` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The necessary binary obstruction and arbitrary-label sufficiency characterize the unique least universal graph by edge inclusion. The statement concerns same-code comparisons only; it does not claim lower bounds for unrestricted cross-code inference.

**Theorem 1.5 (Essential comparisons construct an outer block table).**

Lean statement: `D5/S3/Observer/Separation/FixedBlockEssentialComparisons.outer_of_essential`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Separation/FixedBlockEssentialComparisons.outer_of_essential` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Once essential local comparisons agree, the imported observed-fibre theorem supplies an outer table agreeing with all observed points. No isometry assumption is needed.

**Theorem 1.6 (Cartesian interpolation splits weighted Hamming distance exactly).**

Lean statement: `D5/S3/Observer/Separation/FixedBlockEssentialComparisons.between_weight_split`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Separation/FixedBlockEssentialComparisons.between_weight_split` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The differing coordinates of the original endpoints partition disjointly into the two endpoint-intermediate sets. Their arbitrary coordinate weight sums therefore add exactly.

**Theorem 1.7 (Essential-edge tolerances propagate to weighted real-output fibre bounds).**

Lean statement: `D5/S3/Observer/Separation/FixedBlockEssentialComparisons.weighted_of_essential`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Separation/FixedBlockEssentialComparisons.weighted_of_essential` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Given real-label differences bounded on essential same-code pairs by the sum of differing-coordinate tolerances, recursively interpolate any larger same-code pair. Triangle inequality and exact coordinate partitioning show the same weighted Hamming bound globally. No stochastic model is asserted.

**Theorem 1.8 (On majority-closed binary support, an essential pair changes only one observational cut class).**

Lean statement: `D5/S3/Observer/Separation/FixedBlockEssentialComparisons.essential_differing_same_partition`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Separation/FixedBlockEssentialComparisons.essential_differing_same_partition` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Coordinatewise majority of an essential pair and any third observed point lies in its Cartesian interval, hence equals one endpoint. At every differing coordinate the majority reads the third point. Therefore all differing coordinates have the same relative agreement with an endpoint and induce the same equality partition on observed points.

**Theorem 1.9 (Exact one-cut-class characterization of essential edges on majority-closed binary support).**

Lean statement: `D5/S3/Observer/Separation/FixedBlockEssentialComparisons.essential_iff_same_partition`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Separation/FixedBlockEssentialComparisons.essential_iff_same_partition` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Conversely if every two differing coordinates induce identical equality partitions on observed points, an intermediate observed point must choose either the first endpoint or the second uniformly over every differing coordinate. Its unchanged coordinates agree automatically. Hence there is no third interval point and the comparison is essential.

## References

- Truth anchor: `D5/S3/Observer/Separation/FixedBlockEssentialComparisons.between_lt`
- Truth anchor: `D5/S3/Observer/Separation/FixedBlockEssentialComparisons.between_weight_split`
- Truth anchor: `D5/S3/Observer/Separation/FixedBlockEssentialComparisons.essential_differing_same_partition`
- Truth anchor: `D5/S3/Observer/Separation/FixedBlockEssentialComparisons.essential_iff_same_partition`
- Truth anchor: `D5/S3/Observer/Separation/FixedBlockEssentialComparisons.essential_of_universal_binary`
- Truth anchor: `D5/S3/Observer/Separation/FixedBlockEssentialComparisons.fibre_of_contains_essential`
- Truth anchor: `D5/S3/Observer/Separation/FixedBlockEssentialComparisons.outer_of_essential`
- Truth anchor: `D5/S3/Observer/Separation/FixedBlockEssentialComparisons.universal_binary_iff_contains_essential`
- Truth anchor: `D5/S3/Observer/Separation/FixedBlockEssentialComparisons.weighted_of_essential`
- Dependency: [D5/S3/Observer/Separation/FixedBlockIsometricCompletion](FixedBlockIsometricCompletion.md)
