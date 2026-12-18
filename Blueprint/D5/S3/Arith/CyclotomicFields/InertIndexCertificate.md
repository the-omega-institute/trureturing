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

**Theorem 1.4 (The aggregate finite collision budget is no more than seven times the degree).**

Lean statement: `D5/S3/Arith/CyclotomicFields/InertIndexCertificate.across_levels_sandwich`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/InertIndexCertificate.across_levels_sandwich` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Combining the geometric bin budget, level count and a terminal excess of at most the degree yields the additive seven-degree bound. The actual residue-tree assembly and its global number-field interpretation are separate written suppliers.

**Theorem 1.5 (The first-level balanced cost forces a four-point even fixed bin).**

Lean statement: `D5/S3/Arith/CyclotomicFields/InertIndexCertificate.q2_n13_level_one`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/InertIndexCertificate.q2_n13_level_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Four bins and thirteen points at auxiliary prime two have relaxed collision cost fifteen. The rational bin is odd, the other fixed bin even, and the two conjugate bins have equal load, so the only way to attain fifteen is with four points in the even fixed bin.

**Theorem 1.6 (The four-point even fixed bin forces an additional collision).**

Lean statement: `D5/S3/Arith/CyclotomicFields/InertIndexCertificate.q2_n13_one_extra`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/InertIndexCertificate.q2_n13_one_extra` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both fixed children remain even while the two conjugate children have equal load. At least one next-level collision is unavoidable. Thus the relaxed certificate cannot generally be substituted for the true optimum.

## References

- Truth anchor: `D5/S3/Arith/CyclotomicFields/InertIndexCertificate.across_levels_sandwich`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/InertIndexCertificate.balanced_collision_lower`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/InertIndexCertificate.even_pair_shortfall`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/InertIndexCertificate.one_level_budget`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/InertIndexCertificate.q2_n13_level_one`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/InertIndexCertificate.q2_n13_one_extra`
