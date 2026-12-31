# Exact positive four-term witness classification

## Abstract

OrthostochasticBalancedWitnesses

**Theorem 1.1 (Two distinct normalized balances force equal pairs).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticBalancedWitnesses.two_distinct_normalized_balances_pair`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticBalancedWitnesses.two_distinct_normalized_balances_pair` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A strictly positive four-coordinate product profile with two distinct signs normalized at coordinate zero must have equality in one of the three actual complementary pairings. The signed inner products are literal finite sums.

**Theorem 1.2 (Exact sign choices on a paired profile).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticBalancedWitnesses.normalized_balances_paired01_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticBalancedWitnesses.normalized_balances_paired01_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For equal products within pairs (0,1) and (2,3), the two normalized opposite-within-pair patterns are always valid. The only additional normalized pattern is available precisely when both pair magnitudes are equal. This classifies the two and three witness cases after relabeling any equality pairing.

**Theorem 1.3 (Normalize an actual finite signed zero sum).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticBalancedWitnesses.normalize_signed_balance`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticBalancedWitnesses.normalize_signed_balance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An arbitrary signed balance has a normalized choice with sign +1 at coordinate zero, by global sign reversal. The magnitude profile and actual finite signed zero sum are unchanged.

**Theorem 1.4 (Every complementary equal-pair profile supplies two witnesses).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticBalancedWitnesses.paired_profile_two_normalized_balances`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticBalancedWitnesses.paired_profile_two_normalized_balances` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any of the three literal equal-pair conditions the proof constructs two distinct normalized sign vectors and verifies their finite zero sums. Together with the first theorem this establishes the exact equivalence between multiple positive local witnesses and paired radical products.

## References

- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticBalancedWitnesses.normalize_signed_balance`
- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticBalancedWitnesses.normalized_balances_paired01_iff`
- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticBalancedWitnesses.paired_profile_two_normalized_balances`
- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticBalancedWitnesses.two_distinct_normalized_balances_pair`
