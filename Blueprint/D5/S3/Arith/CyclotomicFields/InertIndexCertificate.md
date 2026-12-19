# Finite arithmetic endpoints for the auxiliary inert common-index certificate

## Abstract

Finite arithmetic endpoints for the auxiliary inert common-index certificate

**Theorem 1.1 (The balanced collision baseline is a lower bound for every occupancy vector).**

Lean statement: `D5/S3/Arith/CyclotomicFields/InertIndexCertificate.balanced_collision_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/InertIndexCertificate.balanced_collision_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Twice the excess over the floor-and-remainder baseline is the sum of consecutive-integer products in the deviations from the lower load. Those products are nonnegative for every integral occupancy, including loads below the baseline.

**Theorem 1.2 (Complete the paired allocation one increment per Frobenius orbit).**

Lean statement: `D5/S3/Arith/CyclotomicFields/InertIndexCertificate.even_pair_shortfall`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/InertIndexCertificate.even_pair_shortfall` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A fixed child first receives its even floor, and each conjugate child its ordinary floor. The shortfall is even and smaller than twice the orbit count, so each selected child orbit consumes one two-point increment.

**Theorem 1.3 (Adding the one rational point retains a uniform variance bound).**

Lean statement: `D5/S3/Arith/CyclotomicFields/InertIndexCertificate.one_level_budget`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/InertIndexCertificate.one_level_budget` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Propagation under arity at least four bounds paired occupancies by eight thirds from the mean. The one rational point gives one linear term and one constant in the centered square sum; the halved variance is bounded by thirty-two ninths per bin plus nineteen sixths per level.

**Theorem 1.4 (The excess over the summed collision baseline is at most seven times the degree).**

Lean statement: `D5/S3/Arith/CyclotomicFields/InertIndexCertificate.across_levels_sandwich`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/InertIndexCertificate.across_levels_sandwich` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For N≥0, suppose the total bin budget is at most 4N/3, the number of levels is at most N/4, and the terminal excess is between zero and N. Each level i must satisfy 0≤Cᵢ−Sᵢ≤(32/9)bᵢ+19/6. The total collision cost plus the terminal excess then lies between the summed baseline and that baseline plus 7N.

## References

- Truth anchor: `D5/S3/Arith/CyclotomicFields/InertIndexCertificate.across_levels_sandwich`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/InertIndexCertificate.balanced_collision_lower`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/InertIndexCertificate.even_pair_shortfall`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/InertIndexCertificate.one_level_budget`
