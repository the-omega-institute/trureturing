# Poisson endpoint deletion

## Abstract

Exact flow and clipping for a count-deletion kernel with two free endpoints.

**Definition 1.1 (One free endpoint).**

Lean statement: `D5/S3/Estimation/SequentialDecisionRisk/PoissonEndpointDeletion.endpointMass`

*Formalization.* `D5/S3/Estimation/SequentialDecisionRisk/PoissonEndpointDeletion.endpointMass` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For return length L and base u ≥ 0, endpoint r has weight u^r divided by the sum of u^i over 0 ≤ i < L. The exponent zero contributes one at u = 0.

**Definition 1.2 (The reference law).**

Lean statement: `D5/S3/Estimation/SequentialDecisionRisk/PoissonEndpointDeletion.jointMass`

*Formalization.* `D5/S3/Estimation/SequentialDecisionRisk/PoissonEndpointDeletion.jointMass` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A state (r,s,k) records the two free endpoint lengths and the number of complete returns. The two endpoint masses and the Poisson singleton of intensity τ are multiplied. The one-loop experiment of horizon N uses u^L = τ/N.

**Theorem 1.3 (The reference law is normalized).**

Lean statement: `D5/S3/Estimation/SequentialDecisionRisk/PoissonEndpointDeletion.jointMass_probability`

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/SequentialDecisionRisk/PoissonEndpointDeletion.jointMass_probability` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For L > 0, every joint singleton mass is nonnegative and the family has sum one.

**Definition 1.4 (The four possible deletions).**

Lean statement: `D5/S3/Estimation/SequentialDecisionRisk/PoissonEndpointDeletion.q`

*Formalization.* `D5/S3/Estimation/SequentialDecisionRisk/PoissonEndpointDeletion.q` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

From (r,s,k), deleting two complete returns has rate (L − 1/2)k(k − 1), and deleting one has rate (L − 1)k. These two transitions preserve the endpoints. A transition that deletes one complete return and shortens exactly one endpoint has rate k for each choice of the shorter length. The count guards exclude unavailable deletions and every other rate is zero.

**Definition 1.5 (Longer endpoints contributing to inflow).**

Lean statement: `D5/S3/Estimation/SequentialDecisionRisk/PoissonEndpointDeletion.endpointTail`

*Formalization.* `D5/S3/Estimation/SequentialDecisionRisk/PoissonEndpointDeletion.endpointTail` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a destination endpoint r, the geometric tail is the sum of u^j over 1 ≤ j ≤ L − 1 − r, with zero for an empty range.

**Theorem 1.6 (Exact inflow at a destination).**

Lean statement: `D5/S3/Estimation/SequentialDecisionRisk/PoissonEndpointDeletion.incoming_mass`

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/SequentialDecisionRisk/PoissonEndpointDeletion.incoming_mass` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At (r,s,k), multiply the joint singleton mass by the sum of four terms. They are (L − 1/2)τ², (L − 1)τ, τ times the tail at r, and τ times the tail at s. The Poisson factorial shifts and the reindexing of longer endpoints give the product identity also at zero intensity and at vanishing singleton masses.

**Definition 1.7 (The rate leaving a source).**

Lean statement: `D5/S3/Estimation/SequentialDecisionRisk/PoissonEndpointDeletion.outgoingRate`

*Formalization.* `D5/S3/Estimation/SequentialDecisionRisk/PoissonEndpointDeletion.outgoingRate` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

At (r,s,k) the rate is (L − 1/2)k(k − 1) + (L − 1 + r + s)k.

**Definition 1.8 (A finite carrier of each row).**

Lean statement: `D5/S3/Estimation/SequentialDecisionRisk/PoissonEndpointDeletion.rowStates`

*Formalization.* `D5/S3/Estimation/SequentialDecisionRisk/PoissonEndpointDeletion.rowStates` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The carrier contains all endpoint pairs and all counts up to the source count, including the source itself.

**Theorem 1.9 (Exact outgoing mass).**

Lean statement: `D5/S3/Estimation/SequentialDecisionRisk/PoissonEndpointDeletion.outgoing_mass`

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/SequentialDecisionRisk/PoissonEndpointDeletion.outgoing_mass` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Summing the deletion rates over the full destination space gives the outgoing rate. There are exactly r shorter first endpoints and s shorter second endpoints. Counts zero and one are included.

**Definition 1.10 (The signed generator).**

Lean statement: `D5/S3/Estimation/SequentialDecisionRisk/PoissonEndpointDeletion.Q`

*Formalization.* `D5/S3/Estimation/SequentialDecisionRisk/PoissonEndpointDeletion.Q` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Subtract the outgoing rate from the diagonal of the deletion rates.

**Definition 1.11 (The clipped one-jump row).**

Lean statement: `D5/S3/Estimation/SequentialDecisionRisk/PoissonEndpointDeletion.clippedRow`

*Formalization.* `D5/S3/Estimation/SequentialDecisionRisk/PoissonEndpointDeletion.clippedRow` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Divide the rates by M = max(N,a), where a is the outgoing rate. The source receives the holding mass 1 − a/M.

**Definition 1.12 (The signed Euler row).**

Lean statement: `D5/S3/Estimation/SequentialDecisionRisk/PoissonEndpointDeletion.signedRow`

*Formalization.* `D5/S3/Estimation/SequentialDecisionRisk/PoissonEndpointDeletion.signedRow` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Add the identity row to the generator row divided by N.

**Theorem 1.13 (Clipping yields probability rows).**

Lean statement: `D5/S3/Estimation/SequentialDecisionRisk/PoissonEndpointDeletion.clippedRow_probability`

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/SequentialDecisionRisk/PoissonEndpointDeletion.clippedRow_probability` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each source and each N > 0 the clipped row has nonnegative entries and sums to one over the full destination space.

**Theorem 1.14 (Exact error of clipping).**

Lean statement: `D5/S3/Estimation/SequentialDecisionRisk/PoissonEndpointDeletion.clipping_row_l1`

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/SequentialDecisionRisk/PoissonEndpointDeletion.clipping_row_l1` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each source and N > 0 the L1 distance to the signed Euler row is 2 max(a/N − 1, 0), bounded by 2(a/N)². The increase at the source and the aggregate decrease at off-diagonal destinations agree.

## References

- Truth anchor: `D5/S3/Estimation/SequentialDecisionRisk/PoissonEndpointDeletion.Q`
- Truth anchor: `D5/S3/Estimation/SequentialDecisionRisk/PoissonEndpointDeletion.clippedRow`
- Truth anchor: `D5/S3/Estimation/SequentialDecisionRisk/PoissonEndpointDeletion.clippedRow_probability`
- Truth anchor: `D5/S3/Estimation/SequentialDecisionRisk/PoissonEndpointDeletion.clipping_row_l1`
- Truth anchor: `D5/S3/Estimation/SequentialDecisionRisk/PoissonEndpointDeletion.endpointMass`
- Truth anchor: `D5/S3/Estimation/SequentialDecisionRisk/PoissonEndpointDeletion.endpointTail`
- Truth anchor: `D5/S3/Estimation/SequentialDecisionRisk/PoissonEndpointDeletion.incoming_mass`
- Truth anchor: `D5/S3/Estimation/SequentialDecisionRisk/PoissonEndpointDeletion.jointMass`
- Truth anchor: `D5/S3/Estimation/SequentialDecisionRisk/PoissonEndpointDeletion.jointMass_probability`
- Truth anchor: `D5/S3/Estimation/SequentialDecisionRisk/PoissonEndpointDeletion.outgoingRate`
- Truth anchor: `D5/S3/Estimation/SequentialDecisionRisk/PoissonEndpointDeletion.outgoing_mass`
- Truth anchor: `D5/S3/Estimation/SequentialDecisionRisk/PoissonEndpointDeletion.q`
- Truth anchor: `D5/S3/Estimation/SequentialDecisionRisk/PoissonEndpointDeletion.rowStates`
- Truth anchor: `D5/S3/Estimation/SequentialDecisionRisk/PoissonEndpointDeletion.signedRow`
