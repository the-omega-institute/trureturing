# Exact signed parity marginal defect

## Abstract

SignedParityMarginal

**Theorem 1.1 (Total expected cardinality).**

Lean statement: `D5/S3/Combinatorics/Probability/SignedParityMarginal.sum_edgeMass`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/SignedParityMarginal.sum_edgeMass` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The sum of marginal masses equals the signed expectation of pattern cardinality.

**Theorem 1.2 (Sharp negative-mass lower inequality).**

Lean statement: `D5/S3/Combinatorics/Probability/SignedParityMarginal.odd_law_distance_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/SignedParityMarginal.odd_law_distance_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An odd-supported signed law of mass one can lower total expected Hamming weight only by its negative mass times the maximal odd-weight difference.

**Theorem 1.3 (Exact negativity of the repair witness).**

Lean statement: `D5/S3/Combinatorics/Probability/SignedParityMarginal.repair_negMass`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/SignedParityMarginal.repair_negMass` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The explicit singleton positive masses and maximal-pattern negative mass are disjoint and have prescribed total negativity.

**Theorem 1.4 (Repair mass identity).**

Lean statement: `D5/S3/Combinatorics/Probability/SignedParityMarginal.repair_total`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/SignedParityMarginal.repair_total` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The total signed mass is exactly the sum of requested marginals plus the weight-difference correction.

**Theorem 1.5 (Repair realizes every requested marginal).**

Lean statement: `D5/S3/Combinatorics/Probability/SignedParityMarginal.repair_marginal`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/SignedParityMarginal.repair_marginal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The maximal odd-pattern subtraction exactly cancels the added coordinate corrections.

**Theorem 1.6 (Repair support retains odd parity).**

Lean statement: `D5/S3/Combinatorics/Probability/SignedParityMarginal.repair_odd_support`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/SignedParityMarginal.repair_odd_support` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Singletons and the chosen odd pattern are the only possible nonzero entries.

**Theorem 1.7 (Exact minimum negative mass in the forbidden simplex).**

Lean statement: `D5/S3/Combinatorics/Probability/SignedParityMarginal.exact_negative_mass`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/SignedParityMarginal.exact_negative_mass` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For nonnegative requested means summing at most one and a maximal odd pattern of size at least three, the minimum negative mass is the deficit divided by the maximal odd cardinality minus one; an explicit signed law attains it.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/SignedParityMarginal.exact_negative_mass`
- Truth anchor: `D5/S3/Combinatorics/Probability/SignedParityMarginal.odd_law_distance_lower`
- Truth anchor: `D5/S3/Combinatorics/Probability/SignedParityMarginal.repair_marginal`
- Truth anchor: `D5/S3/Combinatorics/Probability/SignedParityMarginal.repair_negMass`
- Truth anchor: `D5/S3/Combinatorics/Probability/SignedParityMarginal.repair_odd_support`
- Truth anchor: `D5/S3/Combinatorics/Probability/SignedParityMarginal.repair_total`
- Truth anchor: `D5/S3/Combinatorics/Probability/SignedParityMarginal.sum_edgeMass`
