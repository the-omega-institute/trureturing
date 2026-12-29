# Universal least-favorable mask and one-coordinate minimax attainment

## Abstract

Exact marginal-only additive request fidelity and finite decision envelope

**Theorem 1.1 (The uniform-mode mixture realizes all heterogeneous mismatch marginals).**

Lean statement: `D5/S3/Observer/MeasureSeparation/AdditiveMarginalFidelity.least_favorable_mixture`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/MeasureSeparation/AdditiveMarginalFidelity.least_favorable_mixture` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On an arbitrary finite additive group of cardinality q greater than one, take a nonempty finite packet and prescribed mismatch rates between zero and one minus one over q. Let p-star be a minimal coordinate rate. Use a uniform packet with mixture weight q times p-star divided by q minus one, and otherwise independent coordinates with rates given by each original rate minus p-star divided by one minus the mixture weight. The residual rates lie in the unit interval; the normalized product has these exact marginals, and the full mixture has the prescribed marginals. At weight one all rates are uniform-mask rates, and the residual branch is irrelevant.

**Theorem 1.2 (Uniform additive packet noise erases request fidelity to one over the alphabet size).**

Lean statement: `D5/S3/Observer/MeasureSeparation/AdditiveMarginalFidelity.uniform_averageSuccess`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/MeasureSeparation/AdditiveMarginalFidelity.uniform_averageSuccess` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every finite shared seed, stochastic encoder and stochastic decoder, the uniform mask makes each translated packet have the same uniform distribution. This holds for every input request and seed. Summing the final output law over equiprobable requests gives exactly one over q, since each conditional decoder law sums to one. The mask is independent of all requests and code randomness.

**Theorem 1.3 (One admissible law upper bounds both mean and worst-request correctness).**

Lean statement: `D5/S3/Observer/MeasureSeparation/AdditiveMarginalFidelity.universal_mean_and_worst_upper`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/MeasureSeparation/AdditiveMarginalFidelity.universal_mean_and_worst_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The explicit uniform-plus-residual mixture is chosen solely from the prescribed marginals and works against every finite shared-seed randomized strategy, even one chosen with knowledge of that law. The uniform branch succeeds with mean one over q and the residual branch with mean at most one. Their mixture is at most one minus p-star. At least one request has correctness no larger than the mean, yielding the matching worst-request upper bound.

**Theorem 1.4 (The exact minimax mean and worst-request fidelity is one minus the best mismatch rate).**

Lean statement: `D5/S3/Observer/MeasureSeparation/AdditiveMarginalFidelity.minimax_fidelity`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/MeasureSeparation/AdditiveMarginalFidelity.minimax_fidelity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Consider all independently randomized encoders and decoders using any finite shared seed, and all input-independent additive packet-mask laws with the stated coordinate marginals. Repeat the q-ary request and read a coordinate attaining the minimum rate p-star; its correctness on every request under every admissible law is exactly one minus p-star. The code-independent upper law proves that this is the greatest attainable guaranteed uniform-prior fidelity and the greatest attainable guaranteed worst-request correctness. This is request recovery in one packet, not an end-to-end address accuracy or a multi-round claim.

**Theorem 1.5 (The uniform mode makes the selected lesson independent of receiver-private evidence).**

Lean statement: `D5/S3/Observer/MeasureSeparation/AdditiveMarginalFidelity.uniform_lesson_choice`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/MeasureSeparation/AdditiveMarginalFidelity.uniform_lesson_choice` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At a fixed public context, the private observation induces a stochastic packet, and the sender sees only the packet after independent additive noise and then samples a lesson. Under the uniform mask, integrating the sender choice over every translated packet gives the same lesson distribution, independently of the private observation. This is the actual joint experiment carrier used by the finite decision-value theorem.

**Theorem 1.6 (Even revealed mixture modes give a weighted clean and fixed-lesson decision-value bound).**

Lean statement: `D5/S3/Observer/MeasureSeparation/AdditiveMarginalFidelity.marginal_decision_envelope`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/MeasureSeparation/AdditiveMarginalFidelity.marginal_decision_envelope` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The finite decision experiment includes a joint hidden-state and private-evidence prior, a lesson-dependent outcome kernel, the revealed selected lesson, and a final action payoff. In the uniform-mask mode the lesson distribution is independent of the private evidence, so value is a convex combination of prechosen-lesson values and at most the best fixed-lesson bound. In the residual mode the induced lesson policy is a legitimate private-dependent clean policy and is bounded by the clean value. With alpha equal to q times p-star divided by q minus one, allowing different strategies with the mode revealed gives an upper bound of one minus alpha times the clean value plus alpha times the fixed value, for the same allowed lesson menu and budget.

**Theorem 1.7 (The actual unflagged protocol inherits the same universal decision-value bound).**

Lean statement: `D5/S3/Observer/MeasureSeparation/AdditiveMarginalFidelity.marginal_unrevealed_decision_envelope`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/MeasureSeparation/AdditiveMarginalFidelity.marginal_unrevealed_decision_envelope` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Finite conditional expectations show that an unflagged additive mixture gives the mixture of branch expected utilities with the same policy in both branches. Therefore the explicit admissible code-independent noise law upper bounds every actual unflagged lesson policy by the same clean/fixed envelope. The clean and fixed upper bounds must refer to the same public context and legal menu; the result is not a tight downstream minimax assertion for a specific experimental address system.

## References

- Truth anchor: `D5/S3/Observer/MeasureSeparation/AdditiveMarginalFidelity.least_favorable_mixture`
- Truth anchor: `D5/S3/Observer/MeasureSeparation/AdditiveMarginalFidelity.marginal_decision_envelope`
- Truth anchor: `D5/S3/Observer/MeasureSeparation/AdditiveMarginalFidelity.marginal_unrevealed_decision_envelope`
- Truth anchor: `D5/S3/Observer/MeasureSeparation/AdditiveMarginalFidelity.minimax_fidelity`
- Truth anchor: `D5/S3/Observer/MeasureSeparation/AdditiveMarginalFidelity.uniform_averageSuccess`
- Truth anchor: `D5/S3/Observer/MeasureSeparation/AdditiveMarginalFidelity.uniform_lesson_choice`
- Truth anchor: `D5/S3/Observer/MeasureSeparation/AdditiveMarginalFidelity.universal_mean_and_worst_upper`
