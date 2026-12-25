# Exact symmetric row risk and clique decoder threshold

## Abstract

Exact symmetric row risk and clique decoder threshold

**Theorem 1.1 (Bilinear symm).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/SymmetricRowRisk.bilinear_symm`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/SymmetricRowRisk.bilinear_symm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A symmetric real coefficient matrix makes its finite bilinear expression symmetric.

**Theorem 1.2 (Bilinear difference).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/SymmetricRowRisk.bilinear_difference`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/SymmetricRowRisk.bilinear_difference` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The quadratic form of a difference equals the two diagonal forms minus twice their mixed form.

**Theorem 1.3 (Centered zero sum).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/SymmetricRowRisk.centered_zero_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/SymmetricRowRisk.centered_zero_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Subtracting a constant one-half entry does not change the quadratic form on a zero-total vector.

**Theorem 1.4 (Zero sum quadratic upper).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/SymmetricRowRisk.zero_sum_quadratic_upper`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/SymmetricRowRisk.zero_sum_quadratic_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Coefficients in the unit interval bound a zero-total quadratic form by one half of the squared l1 mass.

**Theorem 1.5 (Fidelity total variation).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/SymmetricRowRisk.fidelity_total_variation`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/SymmetricRowRisk.fidelity_total_variation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For two finite probabilities, squared classical fidelity plus squared total variation is at most one, by finite Cauchy-Schwarz.

**Theorem 1.6 (Symmetric row iff quadratic).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/SymmetricRowRisk.symmetric_row_iff_quadratic`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/SymmetricRowRisk.symmetric_row_iff_quadratic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The unrestricted two-probability symmetric row test is equivalent to all diagonal quadratic tests, with no optimization assumption.

**Theorem 1.7 (Actual kernel equals Wu objective).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/SymmetricRowRisk.kernel_eq_wu_objective`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/SymmetricRowRisk.kernel_eq_wu_objective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual symmetric row quadratic equals the frozen Wu graph objective on the forbidden-pair graph, with zero linear penalties.

**Theorem 1.8 (Clique row threshold).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/SymmetricRowRisk.clique_row_threshold`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/SymmetricRowRisk.clique_row_threshold` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Composing the complete two-probability row test with the existing Wu minimum proves the exact reciprocal independence-number threshold; no graph support optimization is repeated.

**Theorem 1.9 (Route count).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/SymmetricRowRisk.route_count`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/SymmetricRowRisk.route_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The total shared source route weight is one plus the reference dimension times the number of forbidden pairs at the source.

**Theorem 1.10 (Effective kernel).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/SymmetricRowRisk.effective_kernel`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/SymmetricRowRisk.effective_kernel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Identity and cross depolarization scalar route factors realize exactly the symmetric graph coefficient kernel for positive reference dimension.

**Theorem 1.11 (Private route half).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/SymmetricRowRisk.private_route_half`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/SymmetricRowRisk.private_route_half` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the explicit shared budget cap, actual normalized routes are nonnegative, each private singleton receives at least one half, and every source allocation sums to one.

**Theorem 1.12 (Physical clique threshold).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/SymmetricRowRisk.physical_clique_threshold`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/SymmetricRowRisk.physical_clique_threshold` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With the actual shared and private routes, the complete scalar row conditions are equivalent to the precise threshold from the frozen graph minimum.

**Theorem 1.13 (Exists max route weight).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/SymmetricRowRisk.exists_max_route_weight`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/SymmetricRowRisk.exists_max_route_weight` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The prescribed finite source weight bound is attained by an actual source and is positive.

**Theorem 1.14 (Exact graph decoder scalar threshold).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/SymmetricRowRisk.graph_decoder_exact`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/SymmetricRowRisk.graph_decoder_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every finite nonempty forbidden-pair graph and positive integer reference dimension has an attained route budget and normalized actual routes. The exact shared-plus-private scalar row threshold uses the clique number of the complement. The CPTP and finite-group realization remains a separate mathematical proof.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/Projection/SymmetricRowRisk.bilinear_difference`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/SymmetricRowRisk.bilinear_symm`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/SymmetricRowRisk.centered_zero_sum`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/SymmetricRowRisk.clique_row_threshold`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/SymmetricRowRisk.effective_kernel`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/SymmetricRowRisk.exists_max_route_weight`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/SymmetricRowRisk.fidelity_total_variation`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/SymmetricRowRisk.graph_decoder_exact`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/SymmetricRowRisk.kernel_eq_wu_objective`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/SymmetricRowRisk.physical_clique_threshold`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/SymmetricRowRisk.private_route_half`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/SymmetricRowRisk.route_count`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/SymmetricRowRisk.symmetric_row_iff_quadratic`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/SymmetricRowRisk.zero_sum_quadratic_upper`
- Dependency: [D5/S3/Quantum/Recovery/Projection/IncidenceRecoveryCone](IncidenceRecoveryCone.md)
- Dependency: [D5/S3/Quantum/Semigroups/WuQuarticGraph](../../Semigroups/WuQuarticGraph.md)
