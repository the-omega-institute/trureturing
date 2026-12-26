# Recovery from two unlabelled permutation graphs

## Abstract

Exact recovery of a pair of permutations or their composite from one multiset of encoded entries.

**Definition 1.1 (Encoded multiset observation).**

Lean statement: `D5/S3/Combinatorics/Permutation/UnlabelledPermutationComposition.observe`

*Formalization.* `D5/S3/Combinatorics/Permutation/UnlabelledPermutationComposition.observe` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For two permutations A and B of the same finite carrier, the observation adds the multisets of pairs (a(i), c(A(i))) and (b(j), d(B(j))). The four codes are fixed, and each observed pair retains its multiplicity.

**Theorem 1.2 (Recovering the composite).**

Lean statement: `D5/S3/Combinatorics/Permutation/UnlabelledPermutationComposition.composite_recovery_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/UnlabelledPermutationComposition.composite_recovery_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Nicolas El Maalouly, Sebastian Haslebacher, Adrian Taubner, and Lasse Wulf (2025). *On Finding ℓ-Th Smallest Perfect Matchings*. DOI: [10.4230/LIPIcs.ESA.2025.19](https://doi.org/10.4230/LIPIcs.ESA.2025.19). URL: <https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ESA.2025.19>.

*Commentary.*

A single decoder returns B after A for every pair exactly when all four codes are injective and one of the following holds. The set U of second input labels whose b-code occurs among the a-codes has at most one element. The set W of first output labels whose c-code occurs among the d-codes has at most one element. Or U and W coincide as a two-element subset of the shared carrier.

For an identical observation, a moved first-factor value must have its code among the second-factor output codes. A moved second-factor input must have its code among the first-factor input codes. When both overlap sets are the same pair, a change in either factor forces a change in both and the two intermediate transpositions cancel.

A repeated code permits a transposition in one factor while keeping the other factor fixed, which changes the composite. For injective codes, choose any pair from each overlap. Finite extension realizes crossed assignments whose two switched rows give the same multiset. Distinct intermediate pairs yield distinct composites. The two-edge switch is part of the classical alternating-cycle construction for perfect matchings.

**Theorem 1.3 (Recovering both factors).**

Lean statement: `D5/S3/Combinatorics/Permutation/UnlabelledPermutationComposition.factor_recovery_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/UnlabelledPermutationComposition.factor_recovery_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A single decoder returns every ordered permutation pair from its observation exactly when all four codes are injective and U or W has at most one element. A permutation fixed off a set of size at most one is the identity. Fixing one factor determines the other by multiset cancellation and injectivity of its codes.

When both overlaps contain a pair, the crossed assignments give different factors even in the common two-element case. The empty or singleton carrier meets the small-overlap conditions and has a unique ordered pair of permutations.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/UnlabelledPermutationComposition.composite_recovery_iff`
- Truth anchor: `D5/S3/Combinatorics/Permutation/UnlabelledPermutationComposition.factor_recovery_iff`
- Truth anchor: `D5/S3/Combinatorics/Permutation/UnlabelledPermutationComposition.observe`
- Dependency: [D5/S3/ConceptDynamics/Restoration/TargetRecoveryCriterion](../../ConceptDynamics/Restoration/TargetRecoveryCriterion.md)
