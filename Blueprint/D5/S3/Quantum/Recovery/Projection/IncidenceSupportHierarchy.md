# Exact support hierarchy in constant-multiplicity biregular recovery cones

## Abstract

Exact support hierarchy in constant-multiplicity biregular recovery cones

**Theorem 1.1 (Every feasible truncated row cone satisfies the incidence-average lower bound).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/IncidenceSupportHierarchy.supported_routes_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/IncidenceSupportHierarchy.supported_routes_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Uniform nonempty support subsets give actual rowProbability tests. Exact binomial counting and the finite per-source route budget yield the lower threshold on an arbitrary biregular incidence carrier.

**Theorem 1.2 (A literal own route attains the entire truncated support threshold).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/IncidenceSupportHierarchy.supported_routes_attain`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/IncidenceSupportHierarchy.supported_routes_attain` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The own route spreads equally over the incident rows. Cauchy bounds the squared overlap by the support cardinal times the inner product, including tests whose two supports differ.

**Theorem 1.3 (Exact feasible threshold with integer multiplicity and reference rank).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/IncidenceSupportHierarchy.biregular_support_threshold`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/IncidenceSupportHierarchy.biregular_support_threshold` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Combining the two live proofs gives an exact iff for the support-truncated scalar route program with physical same-label denominator n min(n,k) and cross denominator n k. The CPTP and monomial-group attachments remain written mathematics; full support is required for the true unrestricted recovery loss.

**Theorem 1.4 (The literal complement of identity has no twin columns and realizes the hierarchy).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/IncidenceSupportHierarchy.complement_identity_twin_free_hierarchy`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/IncidenceSupportHierarchy.complement_identity_twin_free_hierarchy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every column excludes precisely one row, and all columns are distinct. The general hierarchy specializes to arbitrary row degree, demonstrating why a fixed bounded support test family cannot suffice even after exact twin compression.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/Projection/IncidenceSupportHierarchy.biregular_support_threshold`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/IncidenceSupportHierarchy.complement_identity_twin_free_hierarchy`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/IncidenceSupportHierarchy.supported_routes_attain`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/IncidenceSupportHierarchy.supported_routes_lower`
- Dependency: [D5/S3/Quantum/Recovery/Projection/IncidenceRecoveryCone](IncidenceRecoveryCone.md)
