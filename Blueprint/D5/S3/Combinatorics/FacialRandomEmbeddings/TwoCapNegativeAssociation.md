# Singleton-complement reduction for the two-cap count law

## Abstract

Singleton-complement reduction for the two-cap count law

**Theorem 1.1 (Two disjoint increasing events can occur jointly only through singleton hits).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/TwoCapNegativeAssociation.joint_equals_single_hits`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/TwoCapNegativeAssociation.joint_equals_single_hits` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use disjoint blocks and monotone events depending on their own block, neither allowing the empty configuration. On support of at most two caps, a joint hit consists of precisely one cap in each block.

**Theorem 1.2 (Disjoint OR inequalities lift to arbitrary increasing block events).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/TwoCapNegativeAssociation.cap_two_event_lift`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/TwoCapNegativeAssociation.cap_two_event_lift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For nonnegative configuration weights supported on at most two caps, assume the singleton-hit product inequality for the same weights. Summing the joint equality and using monotonicity then gives the event inequality; probability weights are normalized.

**Theorem 1.3 (One singleton-complement sign controls all exchangeable disjoint block OR tests).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/TwoCapNegativeAssociation.all_disjoint_or_iff_singleton`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/TwoCapNegativeAssociation.all_disjoint_or_iff_singleton` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For m ≥ 2, q ≥ 0 and (m−1)q ≤ p, the other block can grow to the complement and full-partition comparison is ordered by the block-size product.

**Theorem 1.4 (The singleton-complement sign is an exact moment expression).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/TwoCapNegativeAssociation.normalized_singleton_sign`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/TwoCapNegativeAssociation.normalized_singleton_sign` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With the stated nonzero normalizer, the exchangeable capped count law has the indicated normalized singleton-complement sign.

## References

- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/TwoCapNegativeAssociation.all_disjoint_or_iff_singleton`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/TwoCapNegativeAssociation.cap_two_event_lift`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/TwoCapNegativeAssociation.joint_equals_single_hits`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/TwoCapNegativeAssociation.normalized_singleton_sign`
