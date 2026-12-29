# Complete arbitrary-output singleton-row holes and odd degree-three repeated-input classification

## Abstract

SingletonRowOrderHoles

**Theorem 1.1 (Every real law with a singleton input row is determined by its capacity-bounded mass-one submeasure).**

Lean statement: `D5/S3/Combinatorics/Probability/SingletonRowOrderHoles.singleton_decompose`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/SingletonRowOrderHoles.singleton_decompose` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Nonnegative zero rows vanish. The remaining singleton row has total one, and each column determines the original-row mass as the integer capacity minus that submeasure. No assumption on either output word is needed.

**Theorem 1.2 (A unit allocation supported at one atom gives an actual positive integer joint table).**

Lean statement: `D5/S3/Combinatorics/Probability/SingletonRowOrderHoles.atom_singleton_positive`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/SingletonRowOrderHoles.atom_singleton_positive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The real singleton transfer is the cast of two explicit integer row tables, with nonnegative capacities certified by the submeasure bound. The actual four-face observations follow by casting.

**Theorem 1.3 (A difference of two strictly subunit nonnegative real masses that is integral must be zero).**

Lean statement: `D5/S3/Combinatorics/Probability/SingletonRowOrderHoles.integer_strict_difference_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/SingletonRowOrderHoles.integer_strict_difference_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The integer lies strictly between minus one and one, forcing zero.

**Theorem 1.4 (The literal forward product coordinate is baseline mass plus the shifted singleton-row difference).**

Lean statement: `D5/S3/Combinatorics/Probability/SingletonRowOrderHoles.singleton_forward_read`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/SingletonRowOrderHoles.singleton_forward_read` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Evaluate at the actual product x times h times y and use bijectivity of group multiplication to isolate both contributions.

**Theorem 1.5 (The literal reverse product coordinate uses the conjugated right shift).**

Lean statement: `D5/S3/Combinatorics/Probability/SingletonRowOrderHoles.singleton_reverse_read`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/SingletonRowOrderHoles.singleton_reverse_read` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Evaluate at y times x times h, equivalently at the conjugated right-shifted column multiplied by x. The same unit-submeasure difference is exact.

**Theorem 1.6 (Every ambient singleton-row integer-feasibility failure has both baseline output words).**

Lean statement: `D5/S3/Combinatorics/Probability/SingletonRowOrderHoles.singleton_failure_baseline`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/SingletonRowOrderHoles.singleton_failure_baseline` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If one allocation entry equals one, the positive integer table exists. Otherwise all entries are strictly below one, and the two integer output differences force both shifts invariant, hence both original-row baseline words.

**Theorem 1.7 (Complete arbitrary-output ambient singleton-row failure criterion at any mass).**

Lean statement: `D5/S3/Combinatorics/Probability/SingletonRowOrderHoles.singleton_ambient_failure_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/SingletonRowOrderHoles.singleton_ambient_failure_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The product targets must equal the baseline words, and the nonnegative integer second marginal must contain a complete orbit of the two translations. These conditions are also sufficient.

**Theorem 1.8 (Complete arbitrary-output relative-lattice singleton-row hole criterion).**

Lean statement: `D5/S3/Combinatorics/Probability/SingletonRowOrderHoles.singleton_global_hole_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/SingletonRowOrderHoles.singleton_global_hole_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual signed integer condition adds precisely twisted moment zero to the complete ambient classification. Neither output target is restricted in the assumptions.

**Theorem 1.9 (The identity transfer degeneracy has a positive integer lift whenever real feasible).**

Lean statement: `D5/S3/Combinatorics/Probability/SingletonRowOrderHoles.trivial_transfer_positive`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/SingletonRowOrderHoles.trivial_transfer_positive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Only one input row can carry mass; each cell equals an integer column total. This handles all masses without an involution assumption.

**Theorem 1.10 (Real-feasible singleton-row targets of mass at most one are positive integral).**

Lean statement: `D5/S3/Combinatorics/Probability/SingletonRowOrderHoles.singleton_degree_le_one_positive`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/SingletonRowOrderHoles.singleton_degree_le_one_positive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The identity transfer is concentrated, and a nonidentity transfer would require at least its positive order, which is greater than one.

**Theorem 1.11 (Any ambient singleton-row failure requires at least the transfer order many positive column sites).**

Lean statement: `D5/S3/Combinatorics/Probability/SingletonRowOrderHoles.singleton_failure_support_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/SingletonRowOrderHoles.singleton_failure_support_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The complete translation orbit lies in the positive support; it contains one full cyclic orbit of distinct left powers.

**Theorem 1.12 (In a group without nonidentity involutions, two supported column sites cannot give a singleton-row hole).**

Lean statement: `D5/S3/Combinatorics/Probability/SingletonRowOrderHoles.singleton_two_sites_positive`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/SingletonRowOrderHoles.singleton_two_sites_positive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Any nontrivial transfer has order at least three. The exact support condition rules out all such two-site failures, independent of mass.

**Theorem 1.13 (An odd-order conjugator cannot act by nontrivial inversion).**

Lean statement: `D5/S3/Combinatorics/Probability/SingletonRowOrderHoles.odd_order_inversion_commutes`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/SingletonRowOrderHoles.odd_order_inversion_commutes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Squaring the conjugator commutes with the element. Its odd exact order then expresses the conjugator itself as an inverse power of its square.

**Theorem 1.14 (Complete odd-order degree-three repeated-input true-hole classification).**

Lean statement: `D5/S3/Combinatorics/Probability/SingletonRowOrderHoles.odd_degree_three_singleton_hole_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/SingletonRowOrderHoles.odd_degree_three_singleton_hole_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Transfer order must be three, and the entire integer second marginal is one cyclic orbit. The odd-order return normalizes this three-element subgroup only by centralization. Signed eligibility is the exact native twisted moment; unrelated distinct-input degree-three targets are not classified here.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/SingletonRowOrderHoles.atom_singleton_positive`
- Truth anchor: `D5/S3/Combinatorics/Probability/SingletonRowOrderHoles.integer_strict_difference_zero`
- Truth anchor: `D5/S3/Combinatorics/Probability/SingletonRowOrderHoles.odd_degree_three_singleton_hole_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/SingletonRowOrderHoles.odd_order_inversion_commutes`
- Truth anchor: `D5/S3/Combinatorics/Probability/SingletonRowOrderHoles.singleton_ambient_failure_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/SingletonRowOrderHoles.singleton_decompose`
- Truth anchor: `D5/S3/Combinatorics/Probability/SingletonRowOrderHoles.singleton_degree_le_one_positive`
- Truth anchor: `D5/S3/Combinatorics/Probability/SingletonRowOrderHoles.singleton_failure_baseline`
- Truth anchor: `D5/S3/Combinatorics/Probability/SingletonRowOrderHoles.singleton_failure_support_lower`
- Truth anchor: `D5/S3/Combinatorics/Probability/SingletonRowOrderHoles.singleton_forward_read`
- Truth anchor: `D5/S3/Combinatorics/Probability/SingletonRowOrderHoles.singleton_global_hole_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/SingletonRowOrderHoles.singleton_reverse_read`
- Truth anchor: `D5/S3/Combinatorics/Probability/SingletonRowOrderHoles.singleton_two_sites_positive`
- Truth anchor: `D5/S3/Combinatorics/Probability/SingletonRowOrderHoles.trivial_transfer_positive`
- Dependency: [D5/S3/Combinatorics/Probability/RepeatedRowOrderHoles](RepeatedRowOrderHoles.md)
